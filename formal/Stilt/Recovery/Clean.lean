import Stilt.Recovery.Marking
import Stilt.Generics

/-!
# A program without errors never meets the error type

The error type comes from an error, or from a declaration that has one, and never on its own.
`check_clean` proves it for a body: under declarations and a scope without the error type, an
expression in which the checker finds nothing has a type without the error type, and may raise no
error of it. An operand is checked as a part of the expression, so the same holds for each
of them.

So `run` replaces no body of a program without errors (errors.running), and the phases after the
first never see the error type in one (errors.phases).
-/

namespace Stilt.Recovery

/-- What a name stands for has no error. -/
def Found.Clean {α : Type} (P : α → Prop) : Found α → Prop
  | .missing => True
  | .broken => False
  | .found a => P a

def CleanAll (ts : List ETy) : Prop := ∀ t ∈ ts, t.Clean

def Sig.Clean (s : Sig) : Prop := CleanAll s.params ∧ s.result.Clean ∧ ∀ t ∈ s.raises, t.Clean

/-- Declarations without an error. A name may be missing: using it is the error of the body. -/
structure Env.Clean (E : Env) : Prop where
  fn : ∀ f, (E.fn f).Clean Sig.Clean
  const : ∀ x, (E.const x).Clean ETy.Clean
  type : ∀ T, (E.type T).Clean ETy.Clean
  fields : ∀ R, (E.fields R).Clean fun fs => ∀ f ∈ fs, f.2.Clean
  variants : ∀ T, (E.variants T).Clean fun cs => ∀ c ∈ cs, CleanAll c.2
  method : ∀ R m, (E.method R m).Clean Sig.Clean

/-- A type that a body writes never has the error type in it. -/
def TyExpr.Clean : TyExpr → Prop
  | .known t => t.Clean
  | .name .. => True
  | .list t => t.Clean

mutual

def Src.Written : Src → Prop
  | .int .. | .bool .. | .str .. | .unit _ | .nil _ | .var .. => True
  | .field _ e _ | .interp _ e | .raise _ e | .tryE _ e => e.Written
  | .add _ a b | .seq _ a b => a.Written ∧ b.Written
  | .call _ _ args => args.Written
  | .method _ e _ args => e.Written ∧ args.Written
  | .letIn _ _ ann e body => (∀ t ∈ ann, t.Clean) ∧ e.Written ∧ body.Written
  | .ite _ c a b => c.Written ∧ a.Written ∧ b.Written
  | .catchE _ e _ h => e.Written ∧ h.Written
  | .matchE _ e arms => e.Written ∧ arms.Written

def Args.Written : Args → Prop
  | .nil => True
  | .cons e rest => e.Written ∧ rest.Written

def Arms.Written : Arms → Prop
  | .nil => True
  | .cons _ _ _ body rest => body.Written ∧ rest.Written

end

/-- The error type is neither the type nor raised. -/
def Res.Clean (r : Res) : Prop := r.type.Clean ∧ ∀ s ∈ r.sites, s.2.Clean

theorem ETy.Clean.ne_err {t : ETy} (h : t.Clean) : t ≠ .err := by rintro rfl; exact h

theorem Res.at_clean {p : Nat} {t : ETy} {s : List (Nat × ETy)} {ds : List Diag} (ht : t.Clean)
    (hs : ∀ x ∈ s, x.2.Clean) : (Res.at p t s ds).Clean := by
  refine ⟨ht, fun x hx => ?_⟩
  simp only [Res.at, ht.ne_err, ite_false, List.append_nil] at hx
  exact hs x hx

theorem Res.against_clean {c : Code} {w : Option ETy} {p : Nat} {r : Res}
    (hw : ∀ t ∈ w, t.Clean) (hd : (r.against c w p).diags = []) :
    r.diags = [] ∧ (r.Clean → (r.against c w p).Clean) := by
  cases w with
  | none => exact ⟨hd, fun h => h⟩
  | some t =>
    simp only [Res.against, List.append_eq_nil_iff] at hd
    exact ⟨hd.1, fun h => ⟨hw t rfl, h.2⟩⟩

theorem nextWant_clean {w : Option ETy} {t : ETy} (hw : ∀ t ∈ w, t.Clean) (ht : t.Clean) :
    ∀ u ∈ nextWant w t, u.Clean := by
  intro u hu
  cases w with
  | some v => exact hw u hu
  | none =>
    simp only [nextWant] at hu
    split at hu
    · cases hu
    · cases hu; exact ht

theorem getD_clean {w : Option ETy} (hw : ∀ t ∈ w, t.Clean) : (w.getD .never).Clean := by
  cases w with
  | none => trivial
  | some t => exact hw t rfl

theorem caught_clean {s : List (Nat × ETy)} (h : ∀ x ∈ s, x.2.Clean) : (caught s).Clean := by
  unfold caught
  split
  · rename_i ha
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 ha
    exact absurd (by simpa using he) (h x hx).ne_err
  · cases s with
    | nil => trivial
    | cons x s => exact h x List.mem_cons_self

theorem lookup_clean {l : List (Name × ETy)} (h : ∀ x ∈ l, x.2.Clean) {x : Name} {t : ETy}
    (hx : l.lookup x = some t) : t.Clean := h _ (mem_of_lookup hx)

section

variable {E : Env}

theorem Env.Clean.resolve_clean (hE : E.Clean) : ∀ {t : TyExpr}, t.Clean → (E.resolve t).2 = [] →
    (E.resolve t).1.Clean
  | .known _, h, _ => h
  | .name p T, _, h => by
    have := hE.type T
    simp only [Env.resolve] at h ⊢
    cases hT : E.type T with
    | missing => rw [hT] at h; cases h
    | broken => rw [hT] at this; exact this.elim
    | found t => rw [hT] at this; exact this
  | .list t, h, hd => Env.Clean.resolve_clean hE (t := t) h hd

theorem binding_clean {p : Nat} {x : Name} {t : ETy} (ht : t.Clean) (h : (E.binding p x t).2 = []) :
    (E.binding p x t).1.Clean := by
  unfold Env.binding at h ⊢
  split at h
  · cases h
  · exact ht

theorem callRes_clean {p : Nat} {c : Found Sig} {d : Diag} {k : Bool} {n : Nat} {r : Res}
    (hc : c.Clean Sig.Clean) (h : (callRes p c d k n r).diags = []) :
    r.diags = [] ∧ n = (wantsOf c).length ∧
      ((∀ s ∈ r.sites, s.2.Clean) → (callRes p c d k n r).Clean) := by
  cases c with
  | missing => simp [callRes, Res.at] at h
  | broken => exact hc.elim
  | found s =>
    simp only [callRes, Res.at, List.append_eq_nil_iff] at h
    have hn : n = s.params.length := by
      apply Classical.byContradiction
      intro hn
      have := h.1.2
      rw [ite_eq_right hn] at this
      cases this
    refine ⟨h.1.1, hn, fun hs => Res.at_clean hc.2.1 fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hs x hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hc.2.2 t (Option.mem_toList.1 ht)

theorem wantsOf_clean {c : Found Sig} (hc : c.Clean Sig.Clean) : CleanAll (wantsOf c) := by
  cases c with
  | found s => exact hc.1
  | _ => exact fun _ h => nomatch h

theorem payload_clean {q n : Nat} {cs : Found (List (Name × List ETy))} {C : Name}
    (hc : cs.Clean fun cs => ∀ c ∈ cs, CleanAll c.2) (h : (payload q cs C n).2 = []) :
    CleanAll (payload q cs C n).1 := by
  cases cs with
  | missing => simp [payload] at h
  | broken => exact hc.elim
  | found l =>
    simp only [payload] at h ⊢
    cases hl : l.lookup C with
    | none => rw [hl] at h; cases h
    | some ts =>
      rw [hl] at h
      dsimp only at h ⊢
      by_cases hn : ts.length = n
      · rw [ite_eq_left hn]; exact hc _ (mem_of_lookup hl)
      · rw [ite_eq_right hn] at h; cases h

theorem zip_clean {xs : List Name} {ts : List ETy} {Γ : Scope} (ht : CleanAll ts)
    (hΓ : ∀ x ∈ Γ, x.2.Clean) : ∀ x ∈ xs.zip ts ++ Γ, x.2.Clean := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ht _ (List.of_mem_zip hx).2
  · exact hΓ x hx

theorem methodOf_clean (hE : E.Clean) (m : Name) {t : ETy} (ht : t.Clean) :
    (E.methodOf m t).Clean Sig.Clean := by
  cases t <;> first | exact ht.elim | exact hE.method _ _ | trivial

theorem fieldsOf_clean (hE : E.Clean) {t : ETy} (ht : t.Clean) :
    (E.fieldsOf t).Clean fun fs => ∀ f ∈ fs, f.2.Clean := by
  cases t <;> first | exact ht.elim | exact hE.fields _ | trivial

theorem variantsOf_clean (hE : E.Clean) {t : ETy} (ht : t.Clean) :
    (E.variantsOf t).Clean fun cs => ∀ c ∈ cs, CleanAll c.2 := by
  cases t <;> first | exact ht.elim | exact hE.variants _ | trivial

theorem sites_append {a b : List (Nat × ETy)} (ha : ∀ s ∈ a, s.2.Clean) (hb : ∀ s ∈ b, s.2.Clean) :
    ∀ s ∈ a ++ b, s.2.Clean := fun s hs => (List.mem_append.1 hs).elim (ha s) (hb s)

theorem cons_clean {x : Name} {t : ETy} {Γ : Scope} (ht : t.Clean) (hΓ : ∀ x ∈ Γ, x.2.Clean) :
    ∀ y ∈ (x, t) :: Γ, y.2.Clean := fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ ht) (hΓ y)

mutual

/-- **An expression without an error has no error type**, in its type or in what it raises
(errors.error-type): the error type arises from an error alone. -/
theorem check_clean (hE : E.Clean) : ∀ (e : Src) {Γ : Scope} {w : Option ETy} {k : Bool},
    e.Written → (∀ x ∈ Γ, x.2.Clean) → (∀ t ∈ w, t.Clean) → (check E Γ w k e).diags = [] →
      (check E Γ w k e).Clean
  | .int p n, _, w, _, _, _, hw, _ => by
    cases w with
    | none => exact ⟨trivial, fun _ h => nomatch h⟩
    | some t =>
      have := hw t rfl
      cases t <;> first | exact this.elim | exact ⟨trivial, fun _ h => nomatch h⟩
  | .bool .., _, _, _, _, _, _, _ => ⟨trivial, fun _ h => nomatch h⟩
  | .str .., _, _, _, _, _, _, _ => ⟨trivial, fun _ h => nomatch h⟩
  | .unit _, _, _, _, _, _, _, _ => ⟨trivial, fun _ h => nomatch h⟩
  | .nil p, _, w, _, _, _, hw, hd => by
    cases w with
    | none => cases hd
    | some t =>
      have := hw t rfl
      cases t <;> first | exact this.elim | exact ⟨this, fun _ h => nomatch h⟩ | cases hd
  | .var p x, Γ, _, _, _, hΓ, _, hd => by
    simp only [check] at hd ⊢
    cases hx : Γ.lookup x with
    | some t => exact Res.at_clean (lookup_clean hΓ hx) fun _ h => nomatch h
    | none =>
      rw [hx] at hd
      have hc := hE.const x
      dsimp only at hd ⊢
      cases h : E.const x with
      | missing => rw [h] at hd; cases hd
      | broken => rw [h] at hc; exact hc.elim
      | found t => rw [h] at hc; exact Res.at_clean hc fun _ h => nomatch h
  | .field p e f, _, _, k, hwr, hΓ, _, hd => by
    have ih := check_clean hE e (w := none) (k := k) hwr hΓ (fun _ h => nomatch h)
    simp only [check] at hd ⊢
    generalize check E _ none k e = r at ih hd ⊢
    cases hf : E.fieldsOf r.type with
    | missing => rw [hf] at hd; simp [Res.at] at hd
    | broken =>
      rw [hf] at hd
      have := fieldsOf_clean hE (ih hd).1
      rw [hf] at this; exact this.elim
    | found fs =>
      rw [hf] at hd
      dsimp only at hd ⊢
      cases hl : fs.lookup f with
      | none => rw [hl] at hd; simp [Res.at] at hd
      | some t =>
        rw [hl] at hd
        have hr := ih hd
        have := fieldsOf_clean hE hr.1
        rw [hf] at this
        exact Res.at_clean (lookup_clean this hl) hr.2
  | .add p a b, Γ, w, k, hwr, hΓ, hw, hd => by
    have ih := check_clean hE a (k := k) hwr.1 hΓ hw
    have ihb := fun (u : Option ETy) (hu : ∀ t ∈ u, t.Clean) =>
      check_clean hE b (k := k) hwr.2 hΓ hu
    simp only [check] at hd ⊢
    generalize check E Γ w k a = r at ih hd ⊢
    have key : ∀ i : IntTy, ((r.diags ++ ((check E Γ (some (.int i)) k b).against .mismatch
        (some (.int i)) b.pos).diags) = []) → (Res.at p (.int i) (r.sites ++ ((check E Γ
          (some (.int i)) k b).against .mismatch (some (.int i)) b.pos).sites) (r.diags ++
            ((check E Γ (some (.int i)) k b).against .mismatch (some (.int i)) b.pos).diags)).Clean := by
      intro i h
      have hi : ∀ t ∈ some (ETy.int i), t.Clean := fun t ht => by cases ht; trivial
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      obtain ⟨h3, h4⟩ := Res.against_clean hi h2
      exact Res.at_clean trivial (sites_append (ih h1).2 (h4 (ihb _ hi h3)).2)
    cases ht : r.type with
    | err =>
      rw [ht] at hd
      have := (ih (List.append_eq_nil_iff.1 hd).1).1
      rw [ht] at this; exact this.elim
    | int i => rw [ht] at hd; exact key i hd
    | never => rw [ht] at hd; exact key .i64 hd
    | _ => rw [ht] at hd; simp [Res.at] at hd
  | .interp p e, _, _, k, hwr, hΓ, _, hd => by
    have ih := check_clean hE e (w := none) (k := k) hwr hΓ (fun _ h => nomatch h)
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    exact ⟨trivial, (ih hd.1).2⟩
  | .call p f args, _, _, k, hwr, hΓ, _, hd => by
    have ih := checkArgs_clean hE args (k := k) (ts := wantsOf (E.fn f)) hwr hΓ (wantsOf_clean (hE.fn f))
    simp only [check] at hd ⊢
    obtain ⟨h1, hn, h2⟩ := callRes_clean (hE.fn f) hd
    exact h2 (ih (Nat.le_of_eq hn) h1)
  | .method p e m args, _, _, k, hwr, hΓ, _, hd => by
    have ih := check_clean hE e (w := none) (k := k) hwr.1 hΓ (fun _ h => nomatch h)
    have iha := fun ts hts => checkArgs_clean hE args (k := k) (ts := ts) hwr.2 hΓ hts
    simp only [check] at hd ⊢
    generalize check E _ none k e = r at ih hd ⊢
    have hr : r.diags = [] := by
      revert hd
      cases E.methodOf m r.type <;> simp only [callRes, Res.at, List.append_eq_nil_iff] <;>
        intro h <;> simp_all
    have hm := methodOf_clean hE m (ih hr).1
    obtain ⟨h1, hn, h2⟩ := callRes_clean hm hd
    exact h2 (sites_append (ih hr).2
      (iha _ (wantsOf_clean hm) (Nat.le_of_eq hn) (List.append_eq_nil_iff.1 h1).2))
  | .letIn p x ann e body, Γ, w, k, hwr, hΓ, hw, hd => by
    have ih := fun (u : Option ETy) (hu : ∀ t ∈ u, t.Clean) =>
      check_clean hE e (k := k) hwr.2.1 hΓ hu
    have ihb := fun (t : ETy) (ht : t.Clean) =>
      check_clean hE body (w := w) (k := k) hwr.2.2 (cons_clean (x := x) ht hΓ) hw
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    have ht : ∀ t ∈ (ann.map E.resolve).map Prod.fst, t.Clean := by
      intro t ht
      cases ann with
      | none => cases ht
      | some a => cases ht; exact hE.resolve_clean (hwr.1 a rfl) h1
    obtain ⟨h5, h6⟩ := Res.against_clean ht h2
    have hr := h6 (ih _ ht h5)
    have hs := ihb _ (binding_clean hr.1 h3) h4
    exact ⟨hs.1, sites_append hr.2 hs.2⟩
  | .seq _ a b, Γ, w, k, hwr, hΓ, hw, hd => by
    have hu : ∀ t ∈ some ETy.unit, t.Clean := fun t ht => by cases ht; trivial
    have ih := check_clean hE a (k := k) hwr.1 hΓ hu
    have ihb := check_clean hE b (k := k) hwr.2 hΓ hw
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨h1, h2⟩ := Res.against_clean hu hd.1
    exact ⟨(ihb hd.2).1, sites_append (h2 (ih h1)).2 (ihb hd.2).2⟩
  | .ite _ c a b, Γ, w, k, hwr, hΓ, hw, hd => by
    have hu : ∀ t ∈ some ETy.bool, t.Clean := fun t ht => by cases ht; trivial
    have ihc := check_clean hE c (k := k) hwr.1 hΓ hu
    have iha := check_clean hE a (k := k) hwr.2.1 hΓ hw
    have ihb := fun (u : Option ETy) (hu : ∀ t ∈ u, t.Clean) =>
      check_clean hE b (k := k) hwr.2.2 hΓ hu
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hd
    obtain ⟨h4, h5⟩ := Res.against_clean hu h1
    obtain ⟨h6, h7⟩ := Res.against_clean hw h2
    have ha := h7 (iha h6)
    have hn := nextWant_clean hw ha.1
    obtain ⟨h8, h9⟩ := Res.against_clean hn h3
    have hb := h9 (ihb _ hn h8)
    exact ⟨getD_clean (nextWant_clean hn hb.1), sites_append (sites_append (h5 (ihc h4)).2 ha.2) hb.2⟩
  | .raise p e, _, _, k, hwr, hΓ, _, hd => by
    have ih := check_clean hE e (w := none) (k := k) hwr hΓ (fun _ h => nomatch h)
    simp only [check] at hd ⊢
    refine ⟨trivial, sites_append (ih hd).2 fun s hs => ?_⟩
    split at hs
    · cases hs
    · rw [List.mem_singleton.1 hs]; exact (ih hd).1
  | .tryE p e, _, w, _, hwr, hΓ, hw, hd => by
    have ih := check_clean hE e (k := true) hwr hΓ hw
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    exact ih hd.1
  | .catchE p e x h, Γ, w, k, hwr, hΓ, hw, hd => by
    have ih := check_clean hE e (k := true) hwr.1 hΓ hw
    have ihh := fun (t : ETy) (ht : t.Clean) (u : Option ETy) (hu : ∀ t ∈ u, t.Clean) =>
      check_clean hE h (k := k) hwr.2 (cons_clean (x := x) ht hΓ) hu
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨⟨⟨⟨h1, _⟩, _⟩, h2⟩, h3⟩ := hd
    obtain ⟨h4, h5⟩ := Res.against_clean hw h1
    have hr := h5 (ih h4)
    have hn := nextWant_clean hw hr.1
    obtain ⟨h6, h7⟩ := Res.against_clean hn h3
    have hs := h7 (ihh _ (binding_clean (caught_clean hr.2) h2) _ hn h6)
    exact ⟨getD_clean (nextWant_clean hn hs.1), hs.2⟩
  | .matchE p e arms, Γ, w, k, hwr, hΓ, hw, hd => by
    have ih := check_clean hE e (w := none) (k := k) hwr.1 hΓ (fun _ h => nomatch h)
    have iha := fun cs hcs => checkArms_clean hE arms (w := w) (k := k) (cs := cs) (seen := [])
      hwr.2 hΓ hw hcs
    simp only [check, List.append_eq_nil_iff] at hd ⊢
    have hr := ih hd.1.1
    have hs := iha _ (variantsOf_clean hE hr.1) hd.1.2
    exact ⟨hs.1, sites_append hr.2 hs.2⟩

theorem checkArgs_clean (hE : E.Clean) : ∀ (as : Args) {Γ : Scope} {k : Bool} {ts : List ETy},
    as.Written → (∀ x ∈ Γ, x.2.Clean) → CleanAll ts → as.length ≤ ts.length →
      (checkArgs E Γ k ts as).diags = [] → ∀ s ∈ (checkArgs E Γ k ts as).sites, s.2.Clean
  | .nil, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | .cons e rest, Γ, k, [], _, _, _, hl, _ => by simp [Args.length] at hl
  | .cons e rest, Γ, k, t :: ts, hwr, hΓ, hts, hl, hd => by
    have ht : ∀ u ∈ some t, u.Clean := fun u hu => by cases hu; exact hts t List.mem_cons_self
    have ih := check_clean hE e (k := k) hwr.1 hΓ ht
    have ihr := checkArgs_clean hE rest (k := k) (ts := ts) hwr.2 hΓ
      (fun u hu => hts u (List.mem_cons_of_mem _ hu)) (by simpa [Args.length] using hl)
    simp only [checkArgs, List.headD_cons, List.tail_cons, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨h1, h2⟩ := Res.against_clean ht hd.1
    exact sites_append (h2 (ih h1)).2 (ihr hd.2)

theorem checkArms_clean (hE : E.Clean) : ∀ (as : Arms) {Γ : Scope} {w : Option ETy} {k : Bool}
    {cs : Found (List (Name × List ETy))} {seen : List Name}, as.Written → (∀ x ∈ Γ, x.2.Clean) →
      (∀ t ∈ w, t.Clean) → (cs.Clean fun cs => ∀ c ∈ cs, CleanAll c.2) →
        (checkArms E Γ w k cs seen as).diags = [] → (checkArms E Γ w k cs seen as).Clean
  | .nil, _, _, _, _, _, _, _, hw, _, _ => ⟨getD_clean hw, fun _ h => nomatch h⟩
  | .cons q C xs body rest, Γ, w, k, cs, seen, hwr, hΓ, hw, hcs, hd => by
    have ih := fun (Γ' : Scope) (hΓ' : ∀ x ∈ Γ', x.2.Clean) =>
      check_clean hE body (k := k) hwr.1 hΓ' hw
    have ihr := fun (u : Option ETy) (hu : ∀ t ∈ u, t.Clean) =>
      checkArms_clean hE rest (k := k) (cs := cs) (seen := C :: seen) hwr.2 hΓ hu hcs
    simp only [checkArms, List.append_eq_nil_iff] at hd ⊢
    obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := hd
    obtain ⟨h4, h5⟩ := Res.against_clean hw h2
    have hr := h5 (ih _ (zip_clean (payload_clean hcs h1) hΓ) h4)
    have hs := ihr _ (nextWant_clean hw hr.1) h3
    exact ⟨hs.1, sites_append hr.2 hs.2⟩

end

end

end Stilt.Recovery
