import Stilt.Recovery.Marking

/-!
# No diagnostic arises from the error type

Blurring what a program's types say, by putting the error type in place of any part of them,
never adds a diagnostic: `check_mono`. The declarations a body uses may be blurred, as a
signature with an error is, and so may the variables in scope and the type that the body's
place expects.

The statement needs every rule by which the error type is lenient. It is compatible with every
type, has every field and method and satisfies every bound; code that holds an expression of the
error type may raise the error type, so a `try` around it marks something; a raise of the error
type needs no `try` and fits every row; and any arms cover it.
-/

namespace Stilt.Recovery

/-! ## Blurred results -/

/-- The places where blurred code may raise: each place of the code itself, raising a blurred
type, and other places that raise the error type. -/
inductive SitesBlur : List (Nat × ETy) → List (Nat × ETy) → Prop
  | nil : SitesBlur [] []
  | cons {p : Nat} {a b : ETy} {s' s : List (Nat × ETy)} :
      ETy.Blurs a b → SitesBlur s' s → SitesBlur ((p, a) :: s') ((p, b) :: s)
  | err {p : Nat} {s' s : List (Nat × ETy)} : SitesBlur s' s → SitesBlur ((p, .err) :: s') s

theorem SitesBlur.refl : ∀ s : List (Nat × ETy), SitesBlur s s
  | [] => .nil
  | (_, t) :: s => .cons (.refl t) (.refl s)

theorem SitesBlur.append {a' a b' b : List (Nat × ETy)} (h : SitesBlur a' a)
    (h' : SitesBlur b' b) : SitesBlur (a' ++ b') (a ++ b) := by
  induction h with
  | nil => exact h'
  | cons ht _ ih => exact .cons ht ih
  | err _ ih => exact .err ih

/-- What may raise still may once blurred. -/
theorem SitesBlur.ne_nil {s' s : List (Nat × ETy)} (h : SitesBlur s' s) (hs : s ≠ []) : s' ≠ [] := by
  cases h with
  | nil => exact hs
  | cons => exact List.cons_ne_nil _ _
  | err => exact List.cons_ne_nil _ _

/-- One result blurs another: its type and what it raises are blurred, and it has no
diagnostic that the other hasn't, in the order in which the other has them. -/
structure Res.Blurs (r' r : Res) : Prop where
  type : ETy.Blurs r'.type r.type
  sites : SitesBlur r'.sites r.sites
  diags : r'.diags.Sublist r.diags

theorem Res.Blurs.refl (r : Res) : r.Blurs r := ⟨.refl _, .refl _, List.Sublist.refl _⟩

/-- A signature with parts of it replaced by the error type. -/
structure Sig.Blurs (s' s : Sig) : Prop where
  params : AllBlur s'.params s.params
  result : ETy.Blurs s'.result s.result
  raises : (s'.raises = none ∧ s.raises = none) ∨
    ∃ a b, s'.raises = some a ∧ s.raises = some b ∧ ETy.Blurs a b

/-- What a name stands for, blurred: a declaration whose every use has the error type may stand
in the place of anything. -/
inductive Found.Blurs {α : Type} (R : α → α → Prop) : Found α → Found α → Prop
  | broken (f : Found α) : Found.Blurs R .broken f
  | missing : Found.Blurs R .missing .missing
  | found {a b : α} : R a b → Found.Blurs R (.found a) (.found b)

/-- The variants of a type, with their payloads blurred. -/
inductive VariantsBlur : List (Name × List ETy) → List (Name × List ETy) → Prop
  | nil : VariantsBlur [] []
  | cons {C : Name} {as bs : List ETy} {l' l : List (Name × List ETy)} :
      AllBlur as bs → VariantsBlur l' l → VariantsBlur ((C, as) :: l') ((C, bs) :: l)

/-- The declarations of a program, with parts of them replaced by the error type. -/
structure Env.Blurs (E' E : Env) : Prop where
  fn : ∀ f, Found.Blurs Sig.Blurs (E'.fn f) (E.fn f)
  const : ∀ x, Found.Blurs ETy.Blurs (E'.const x) (E.const x)
  type : ∀ T, Found.Blurs ETy.Blurs (E'.type T) (E.type T)
  fields : ∀ R, Found.Blurs NamedBlur (E'.fields R) (E.fields R)
  variants : ∀ T, Found.Blurs VariantsBlur (E'.variants T) (E.variants T)
  method : ∀ R m, Found.Blurs Sig.Blurs (E'.method R m) (E.method R m)
  shows : ∀ R, E.shows R = true → E'.shows R = true
  clash : E'.clash = E.clash

theorem Sig.Blurs.refl (s : Sig) : s.Blurs s :=
  ⟨.refl _, .refl _, by cases h : s.raises <;> simp [ETy.Blurs.refl]⟩

theorem VariantsBlur.refl : ∀ l : List (Name × List ETy), VariantsBlur l l
  | [] => .nil
  | (_, ts) :: l => .cons (.refl ts) (.refl l)

theorem Found.Blurs.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ f : Found α, Found.Blurs R f f
  | .missing => .missing
  | .broken => .broken _
  | .found a => .found (hR a)

theorem Env.Blurs.refl (E : Env) : E.Blurs E where
  fn _ := .refl Sig.Blurs.refl _
  const _ := .refl ETy.Blurs.refl _
  type _ := .refl ETy.Blurs.refl _
  fields _ := .refl NamedBlur.refl _
  variants _ := .refl VariantsBlur.refl _
  method _ _ := .refl Sig.Blurs.refl _
  shows _ h := h
  clash := rfl

/-! ## The parts of the checker -/

/-- A list that may hold a diagnostic, and holds none when the other holds none. -/
theorem sublist_if {c' c : Prop} [Decidable c'] [Decidable c] {d : Diag} (h : c → c') :
    (if c' then [] else [d]).Sublist (if c then [] else [d]) := by
  by_cases hc : c
  · simp [hc, h hc]
  · by_cases hc' : c' <;> simp [hc, hc']

theorem Res.at_blurs {p : Nat} {t' t : ETy} {s' s : List (Nat × ETy)} {ds' ds : List Diag}
    (ht : ETy.Blurs t' t) (hs : SitesBlur s' s) (hd : ds'.Sublist ds) :
    (Res.at p t' s' ds').Blurs (Res.at p t s ds) := by
  refine ⟨ht, hs.append ?_, hd⟩
  by_cases h' : t' = .err
  · by_cases h : t = .err
    · simp only [h', h, ite_true]; exact .refl _
    · simp only [h', h, ite_true, ite_false]; exact .err .nil
  · have h : t ≠ .err := by
      rintro rfl
      cases ht <;> exact h' rfl
    simp only [h', h, ite_false]; exact .nil

theorem Res.against_blurs {c : Code} {w' w : Option ETy} {p : Nat} {r' r : Res}
    (hw : WantBlurs w' w) (h : r'.Blurs r) : (r'.against c w' p).Blurs (r.against c w p) := by
  cases hw with
  | nothing => exact h
  | type ht =>
    exact ⟨ht, h.sites, h.diags.append (sublist_if fun hf => ETy.fits_mono h.type ht hf)⟩
  | err => exact ⟨.err _, h.sites, by simpa [Res.against] using h.diags⟩

theorem nextWant_blurs {w' w : Option ETy} {t' t : ETy} (hw : WantBlurs w' w)
    (ht : ETy.Blurs t' t) : WantBlurs (nextWant w' t') (nextWant w t) := by
  cases hw with
  | nothing =>
    by_cases hn : t = .never
    · subst hn
      cases ht with
      | err => simpa [nextWant] using WantBlurs.err
      | refl => simpa [nextWant] using WantBlurs.nothing
    · have hn' : t' ≠ .never := by
        rintro rfl
        cases ht; exact hn rfl
      simpa [nextWant, hn, hn'] using WantBlurs.type ht
  | type h => exact .type h
  | err => simpa [nextWant] using WantBlurs.of_err _

/-- The type of the branches, which is `Never` when each of them has type `Never`. -/
theorem getD_blurs {w' w : Option ETy} (hw : WantBlurs w' w) :
    ETy.Blurs (w'.getD .never) (w.getD .never) := by
  cases hw with
  | nothing => exact .refl _
  | type h => exact h
  | err => exact .err _

theorem Env.Blurs.resolve_blurs {E' E : Env} (hE : E'.Blurs E) :
    ∀ a : TyExpr, ETy.Blurs (E'.resolve a).1 (E.resolve a).1 ∧
      (E'.resolve a).2.Sublist (E.resolve a).2
  | .known t => ⟨.refl t, List.Sublist.refl _⟩
  | .name p T => by
    have h := hE.type T
    simp only [Env.resolve]
    generalize E'.type T = f' at h
    generalize E.type T = f at h
    cases h with
    | broken => exact ⟨.err _, List.nil_sublist _⟩
    | missing => exact ⟨.refl _, List.Sublist.refl _⟩
    | found h => exact ⟨h, List.Sublist.refl _⟩
  | .list t => ⟨.list (Env.Blurs.resolve_blurs hE t).1, (Env.Blurs.resolve_blurs hE t).2⟩

theorem Env.Blurs.binding_blurs {E' E : Env} (hE : E'.Blurs E) (p : Nat) (x : Name) {t' t : ETy}
    (ht : ETy.Blurs t' t) : ETy.Blurs (E'.binding p x t').1 (E.binding p x t).1 ∧
      (E'.binding p x t').2 = (E.binding p x t).2 := by
  simp only [Env.binding, hE.clash]
  split
  · exact ⟨.refl _, rfl⟩
  · exact ⟨ht, rfl⟩

theorem Env.Blurs.fieldsOf_blurs {E' E : Env} (hE : E'.Blurs E) {t' t : ETy} (ht : ETy.Blurs t' t) :
    Found.Blurs NamedBlur (E'.fieldsOf t') (E.fieldsOf t) := by
  cases ht with
  | err => exact .broken _
  | refl => cases t' <;> first | exact .missing | exact .broken _ | exact hE.fields _
  | list => exact .missing

theorem Env.Blurs.variantsOf_blurs {E' E : Env} (hE : E'.Blurs E) {t' t : ETy} (ht : ETy.Blurs t' t) :
    Found.Blurs VariantsBlur (E'.variantsOf t') (E.variantsOf t) := by
  cases ht with
  | err => exact .broken _
  | refl => cases t' <;> first | exact .missing | exact .broken _ | exact hE.variants _
  | list => exact .missing

theorem Env.Blurs.methodOf_blurs {E' E : Env} (hE : E'.Blurs E) (m : Name) {t' t : ETy}
    (ht : ETy.Blurs t' t) : Found.Blurs Sig.Blurs (E'.methodOf m t') (E.methodOf m t) := by
  cases ht with
  | err => exact .broken _
  | refl => cases t' <;> first | exact .missing | exact .broken _ | exact hE.method _ _
  | list => exact .missing

theorem Env.Blurs.showable_blurs {E' E : Env} (hE : E'.Blurs E) {t' t : ETy} (ht : ETy.Blurs t' t)
    (h : E.showable t = true) : E'.showable t' = true := by
  induction ht with
  | err => rfl
  | refl t =>
    induction t with
    | list _ ih => exact ih h
    | record | variant => exact hE.shows _ h
    | _ => rfl
  | list _ ih => exact ih h

/-- The type that each argument is checked against. -/
theorem headD_blurs {ts' ts : List ETy} (h : AllBlur ts' ts ∨ ts' = []) :
    ETy.Blurs (ts'.headD .err) (ts.headD .err) ∧ (AllBlur ts'.tail ts.tail ∨ ts'.tail = []) := by
  rcases h with h | rfl
  · cases h with
    | nil => exact ⟨.refl _, .inl .nil⟩
    | cons h h' => exact ⟨h, .inl h'⟩
  · exact ⟨.err _, .inr rfl⟩

theorem wantsOf_blurs {c' c : Found Sig} (h : Found.Blurs Sig.Blurs c' c) :
    AllBlur (wantsOf c') (wantsOf c) ∨ wantsOf c' = [] := by
  cases h with
  | broken => exact .inr rfl
  | missing => exact .inr rfl
  | found h => exact .inl h.params

theorem callRes_blurs {p : Nat} {c' c : Found Sig} {d : Diag} {k : Bool} {n : Nat} {r' r : Res}
    (hc : Found.Blurs Sig.Blurs c' c) (h : r'.Blurs r) :
    (callRes p c' d k n r').Blurs (callRes p c d k n r) := by
  cases hc with
  | missing =>
    exact Res.at_blurs (.refl _) (h.sites.append (.refl _)) (h.diags.append (List.Sublist.refl _))
  | broken =>
    cases c with
    | missing =>
      exact Res.at_blurs (.refl _) (h.sites.append (.refl _))
        (h.diags.trans (List.sublist_append_left _ _))
    | broken => exact Res.at_blurs (.refl _) (h.sites.append (.refl _)) h.diags
    | found s =>
      refine Res.at_blurs (.err _) (h.sites.append ?_) (h.diags.trans ?_)
      · cases s.raises with
        | none => exact .err .nil
        | some E => exact .cons (.err _) .nil
      · rw [List.append_assoc]; exact List.sublist_append_left _ _
  | @found s' s hs =>
    have hlen := hs.params.length_eq
    refine Res.at_blurs hs.result (h.sites.append ?_) ((h.diags.append ?_).append ?_)
    · rcases hs.raises with ⟨h', h⟩ | ⟨a, b, h', h, hab⟩
      · rw [h', h]; exact .nil
      · rw [h', h]; exact .cons hab .nil
    · rw [hlen]; exact List.Sublist.refl _
    · refine sublist_if fun hm => ?_
      rcases hs.raises with ⟨h', h⟩ | ⟨a, b, h', h, hab⟩
      · simp [h']
      · simp only [h, Option.all_some, decide_eq_true_eq, Bool.or_eq_true] at hm
        rcases hm with rfl | hm
        · cases hab <;> simp [h']
        · simp [hm]

theorem SitesBlur.any_err {s' s : List (Nat × ETy)} (h : SitesBlur s' s)
    (hs : s'.any (·.2 = .err) = false) :
    s.any (·.2 = .err) = false ∧
      ((s' = [] ∧ s = []) ∨ ∃ p a b l' l, s' = (p, a) :: l' ∧ s = (p, b) :: l ∧ ETy.Blurs a b) := by
  induction h with
  | nil => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | @cons p a b l' l hab _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs ⊢
    refine ⟨⟨?_, (ih hs.2).1⟩, .inr ⟨p, a, b, l', l, rfl, rfl, hab⟩⟩
    rintro rfl
    cases hab <;> exact hs.1 rfl
  | err => simp at hs

theorem caught_blurs {s' s : List (Nat × ETy)} (h : SitesBlur s' s) :
    ETy.Blurs (caught s') (caught s) := by
  unfold caught
  by_cases hs : s'.any (·.2 = .err) = true
  · rw [ite_eq_left hs]; exact .err _
  · have hs : s'.any (·.2 = .err) = false := Bool.eq_false_iff.2 hs
    obtain ⟨he, h⟩ := h.any_err hs
    rw [hs, he]
    rcases h with ⟨rfl, rfl⟩ | ⟨p, a, b, l', l, rfl, rfl, hab⟩
    · exact .refl _
    · exact hab

theorem twoErrors_blurs {t' t : ETy} (ht : ETy.Blurs t' t) {s' s : List (Nat × ETy)}
    (h : SitesBlur s' s) : (twoErrors t' s').Sublist (twoErrors t s) := by
  induction h with
  | nil => exact List.Sublist.refl _
  | @cons p a b _ _ hab _ ih =>
    unfold twoErrors at ih ⊢
    by_cases hf : b.fits t = true
    · simpa [hf, ETy.fits_mono hab ht hf] using ih
    · by_cases hf' : a.fits t' = true
      · simpa [hf, hf'] using ih.cons _
      · simpa [hf, hf'] using ih
  | err _ ih => simpa [twoErrors] using ih

theorem rowDiags_blurs {w' w : Option ETy}
    (hw : (w' = none ∧ w = none) ∨ ∃ a b, w' = some a ∧ w = some b ∧ ETy.Blurs a b)
    {s' s : List (Nat × ETy)} (h : SitesBlur s' s) :
    (rowDiags w' s').Sublist (rowDiags w s) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
  · induction h with
    | nil => exact List.Sublist.refl _
    | @cons p a b _ _ hab _ ih =>
      simp only [rowDiags] at ih ⊢
      by_cases hf : b = .err
      · have : a = .err := by subst hf; cases hab <;> rfl
        simpa [hf, this] using ih
      · by_cases hf' : a = .err
        · simpa [hf, hf'] using ih.cons _
        · simpa [hf, hf'] using ih
    | err _ ih => simpa [rowDiags] using ih
  · exact twoErrors_blurs hab h

theorem VariantsBlur.lookup {l' l : List (Name × List ETy)} (h : VariantsBlur l' l) (C : Name) :
    (l'.lookup C = none ∧ l.lookup C = none) ∨
      ∃ as bs, l'.lookup C = some as ∧ l.lookup C = some bs ∧ AllBlur as bs := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons D as bs _ _ hab _ ih =>
    by_cases hx : C = D
    · subst hx; exact .inr ⟨as, bs, by simp, by simp, hab⟩
    · have hne : (C == D) = false := by simp [hx]
      simpa [List.lookup_cons, hne] using ih

theorem allBlur_replicate {ts : List ETy} : AllBlur (List.replicate ts.length .err) ts := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (.err t) ih

theorem payload_blurs {q : Nat} {cs' cs : Found (List (Name × List ETy))} {C : Name} {n : Nat}
    (h : Found.Blurs VariantsBlur cs' cs) :
    AllBlur (payload q cs' C n).1 (payload q cs C n).1 ∧
      (payload q cs' C n).2.Sublist (payload q cs C n).2 := by
  have hrep : AllBlur (List.replicate n .err) (List.replicate n .err) := .refl _
  cases h with
  | missing => exact ⟨hrep, List.Sublist.refl _⟩
  | broken =>
    refine ⟨?_, List.nil_sublist _⟩
    cases cs with
    | missing => exact hrep
    | broken => exact hrep
    | found l =>
      simp only [payload]
      split
      · exact hrep
      · split
        · rename_i hts; subst hts; exact allBlur_replicate
        · exact hrep
  | found h =>
    unfold payload
    rcases h.lookup C with ⟨h', h⟩ | ⟨as, bs, h', h, hab⟩
    · simp only [h', h]; exact ⟨hrep, List.Sublist.refl _⟩
    · simp only [h', h, hab.length_eq]
      split
      · exact ⟨hab, List.Sublist.refl _⟩
      · exact ⟨hrep, List.Sublist.refl _⟩

theorem unreachable_blurs {q : Nat} {cs' cs : Found (List (Name × List ETy))} {C : Name}
    {seen : List Name} (h : Found.Blurs VariantsBlur cs' cs) :
    (unreachable q cs' C seen).Sublist (unreachable q cs C seen) := by
  cases h with
  | broken => exact List.nil_sublist _
  | missing => exact List.Sublist.refl _
  | found => exact List.Sublist.refl _

theorem VariantsBlur.names {l' l : List (Name × List ETy)} (h : VariantsBlur l' l) :
    l'.map Prod.fst = l.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem uncovered_blurs {p : Nat} {cs' cs : Found (List (Name × List ETy))} {names : List Name}
    (h : Found.Blurs VariantsBlur cs' cs) :
    (uncovered p cs' names).Sublist (uncovered p cs names) := by
  cases h with
  | broken => exact List.nil_sublist _
  | missing => exact List.Sublist.refl _
  | @found l' l h =>
    have hall : ∀ m : List (Name × List ETy),
        m.all (·.1 ∈ names) = (m.map Prod.fst).all (· ∈ names) := by
      intro m; simp [List.all_map, Function.comp_def]
    simp only [uncovered, hall, h.names]
    exact List.Sublist.refl _

end Stilt.Recovery
