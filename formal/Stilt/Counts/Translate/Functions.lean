import Stilt.Counts.Translate.Dispatch
import Stilt.Counts.Translate.Sim

/-!
# Function values

What the code of a closure literal does, of a declared function used as a value, and of a call of
either. A literal keeps a copy of each variable that its body reads (expressions.capture).
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Known} {n : Nat} {F : Fn} {l : Exits} {K : Site}
  {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World} {τ : Ty}

theorem fnParts_inv {ps : List (Mode × Ty)} {σ : Ty} (h : fnParts τ = some (ps, σ)) :
    ∃ ρ, τ = .fn ps σ ρ := by
  cases τ with
  | fn _ _ ρ => cases h; exact ⟨ρ, rfl⟩
  | _ => cases h

theorem lamAt_inv {L : Lam} {k : Nat} (h : lamAt D L = some k) :
    D.fns.length ≤ k ∧ D.lams[k - D.fns.length]? = some L := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  rw [Bool.and_eq_true] at hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := of_decide_eq_true hp.1
  obtain ⟨⟨h₅⟩, -⟩ := Option.isSome_iff_exists.1 hp.2
  refine ⟨Nat.le_add_right .., ?_⟩
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt]
  congr 1
  generalize D.lams[j] = M at h₁ h₂ h₃ h₄ h₅
  cases M; cases L; simp only at h₁ h₂ h₃ h₄ h₅; subst h₁ h₂ h₃ h₄ h₅; rfl

theorem copies_star : ∀ (qs : List Nat) {r pc : Nat} {R : List Val},
    CodeAt P K.fn pc (copies qs r) → (∀ q ∈ qs, q < r) →
      ∃ R', Star P (K.at pc R wd) (K.at (pc + qs.length) R' wd) ∧
        (∀ (i : Nat) q, qs[i]? = some q → look R' (r + i) = look R q) ∧
        ∀ y < r, look R' y = look R y
  | [], _, _, R, _, _ => ⟨R, .refl _, by simp, fun _ _ => rfl⟩
  | q :: qs, r, pc, R, hc, hq => by
    obtain ⟨R', s, h₁, h₂⟩ := copies_star qs (R := put R r (look R q)) hc.tail
      fun y hy => Nat.lt_succ_of_lt (hq y (List.mem_cons_of_mem _ hy))
    have low : ∀ y < r, look R' y = look R y := fun y hy =>
      (h₂ y (Nat.lt_succ_of_lt hy)).trans (Builds.look_put_ne _ _ (Nat.ne_of_lt hy))
    refine ⟨R', ?_, fun i y hi => ?_, low⟩
    · rw [List.length_cons, show pc + (qs.length + 1) = pc + 1 + qs.length by omega]
      exact (Star.copy hc.head).trans s
    · cases i with
      | zero =>
        cases hi
        exact (h₂ r (Nat.lt_succ_self r)).trans (Builds.look_put_same ..)
      | succ i =>
        have := h₁ i y (by simpa using hi)
        rw [show r + (i + 1) = r + 1 + i by omega, this]
        exact Builds.look_put_ne _ _
          (Nat.ne_of_lt (hq y (List.mem_cons_of_mem _ (List.mem_of_getElem? (by simpa using hi)))))

theorem copies_length : ∀ (qs : List Nat) (r : Nat), (copies qs r).length = qs.length
  | [], _ => rfl
  | _ :: qs, r => by rw [copies, List.length_cons, copies_length qs, List.length_cons]

/-- **A closure literal** makes an object of its function's number and of what it captures. -/
theorem closure_post {ps : List Param} {σ : Ty} {θ : Row} {b : Expr}
    (hc : comp D F (.closure ps σ θ b) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.closure ps σ θ b) (ρ, w)) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨k, hk, ⟨hτ, hm, hs⟩, rfl⟩ := hc
  obtain ⟨ρ', rfl⟩ := fnParts_inv hτ
  obtain ⟨hle, hL⟩ := lamAt_inv hk
  have e' : Env D R (newestOf (Expr.captures ps b) ρ) (lamIn ps σ θ b Γ).2 := e.newest _
  have hreg : ∀ q ∈ (lamIn ps σ θ b Γ).2.map (·.2.reg), q < r := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hb.lt p (mem_of_mem_newestOf hp)
  show Post P D K F l Γ r _ R _ _
    (.done (Value.closure (newestOf (Expr.captures ps b) ρ) ps σ θ b) (ρ, w))
  generalize hcs : (lamIn ps σ θ b Γ).2 = cs at ha hs e' hreg ⊢
  generalize newestOf (Expr.captures ps b) ρ = captured at e' ⊢
  have hcaps : (lamIn ps σ θ b Γ).1.caps = cs.map fun p => (p.1, p.2.type) := by rw [← hcs]; rfl
  have hlc : captured.length = cs.length := by simpa using congrArg List.length e'.names
  obtain ⟨R₁, s₁, h₁, h₂⟩ := copies_star (wd := wd) (cs.map (·.2.reg))
    (R := put R r (.num (.ofNat (k + 1)))) ha.left.tail fun q hq => Nat.lt_succ_of_lt (hreg q hq)
  have low : ∀ y < r, look R₁ y = look R y := fun y hy =>
    (h₂ y (Nat.lt_succ_of_lt hy)).trans (Builds.look_put_ne _ _ (Nat.ne_of_lt hy))
  rw [List.length_map] at s₁
  refine Post.from (r' := r) (R' := R₁) ?_ ((Star.num ha.left.head).trans s₁)
    (fun y hy _ => low y hy) (Nat.le_refl _)
  have hlen : pc + (Instr.num r (.ofNat (k + 1)) :: copies (cs.map (·.2.reg)) (r + 1) ++
      Instr.node r (List.range' r (cs.length + 1)) :: clears r cs.length).length =
      pc + 1 + cs.length + (cs.length + 1) := by
    simp only [clears, List.length_append, List.length_cons, List.length_map, List.length_range',
      copies_length]
    omega
  rw [hlen]
  refine node_post (l := l) (ha.right.cast (by
    simp only [List.length_cons, copies_length, List.length_map]; omega)) ?_
    (e.same fun q hq _ => low _ (hb.lt q hq)) hb hw
  have hr : look R₁ r = .num (.ofNat (k + 1)) :=
    (h₂ r (Nat.lt_succ_self r)).trans (Builds.look_put_same ..)
  rw [List.range'_succ, List.map_cons, hr]
  refine .fn (L := (lamIn ps σ θ b Γ).1) (.closure hle hL ?_) hm (by simp [hcaps, hlc])
    (by simpa [hlc] using hs) (by simp [hlc]) fun i τ v u ht hv hu => ?_
  · rw [e'.names, hcaps]; simp
  · rw [hcaps, List.map_map, List.getElem?_map] at ht
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ht
    have hi := (List.getElem?_eq_some_iff.1 hp).1
    rw [List.getElem?_map, List.getElem?_range' hi, Option.map_some] at hu
    cases hu
    rw [Nat.one_mul, h₁ i p.2.reg (by rw [List.getElem?_map, hp]; rfl)]
    have hrp : p.2.reg ≠ r :=
      Nat.ne_of_lt (hreg _ (List.mem_map.2 ⟨p, List.mem_of_getElem? hp, rfl⟩))
    rw [Builds.look_put_ne _ _ hrp]
    exact e'.items i v p.2 hv (by rw [List.getElem?_map, hp]; rfl)

/-- **A declared function as a value** is an object of its number. -/
theorem fnRef_post {f : Name} {tys : List Ty} {rows : List Row}
    (hc : comp D F (.fnRef f tys rows) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.fnRef f tys rows) (ρ, w)) := by
  cases tys with
  | cons => simp only [comp, reduceCtorEq] at hc
  | nil =>
    cases rows with
    | cons => simp only [comp, reduceCtorEq] at hc
    | nil =>
      simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Prod.exists,
        Option.some.injEq] at hc
      obtain ⟨g, d, hg, ⟨hτ, hm⟩, rfl⟩ := hc
      obtain ⟨k, rfl, hd, hf, htp, hrp⟩ := fnAt_inv hg
      obtain ⟨ρ', rfl⟩ := fnParts_inv hτ
      have hname : d.name = f := by simpa using List.find?_some hf
      subst hname
      have hr : look (put R r (.num (.ofNat (k + 1)))) r = .num (.ofNat (k + 1)) :=
        Builds.look_put_same ..
      refine Post.from (r' := r) (R' := put R r (.num (.ofNat (k + 1)))) ?_ (.num ha.head)
        (.put (Nat.le_refl _) _) (Nat.le_refl _)
      refine node_post (l := l) (n := 0) (xs := [r]) ha.tail ?_ (e.put hb (Nat.le_refl _) _) hb hw
      rw [List.map_cons, hr]
      exact .fn (L := lamOf d) (.function hd hf htp hrp) hm rfl (by decide) rfl (by simp)

/-- A result has the type that is expected of a call: no value has the type `Never`. -/
theorem Rep.expected {σ : Ty} {v : Value} {u : Val} (h : Rep D σ v u) (hσ : σ = τ ∨ σ = .never) :
    Rep D τ v u := by
  rcases hσ with rfl | rfl
  · exact h
  · cases h with | record hd => simp [fieldsOf] at hd

/-- **A call of a function value.** -/
theorem value_call_post (h : Sim P D n) (ht : Table P D) {f : Expr} {as : List Arg} {σ : Ty}
    (hf : named D f = none) (hc : comp D F (.call f as σ) τ Γ r l pc = some code)
    (ha : CodeAt P K.fn pc code) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.call f as σ) (ρ, w)) := by
  simp only [comp, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨a, h₁, ps, υ, hυ, b, xs, ios, h₂, ⟨hτ, hn, hD⟩, rfl⟩ := hc
  generalize hq : pc + a.length + b.length + 2 = q at ha ⊢
  generalize htt : r + 1 + ps.length = t at ha ⊢
  generalize hen : q + (dispatch r t xs ios 0 (callees D ps υ) q).length = en at ha ⊢
  have hdl := dispatch_length r t xs ios en 0 (callees D ps υ) q
  have hlen : pc + (a ++ b ++ [Instr.num t 0, .part t r t] ++
      dispatch r t xs ios en (callees D ps υ) q ++ [Instr.move r (r + 1)]).length = en + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hdl]; omega
  rw [hlen]
  have c₁ := ha.left.left.right.cast (pc' := pc + a.length + b.length) (by
    simp only [List.length_append]; omega)
  have c₂ := ha.left.right.cast (pc' := q) (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have c₃ := (ha.right.cast (pc' := en) (by
    simp only [List.length_append, List.length_cons, List.length_nil, hdl]; omega)).head
  obtain ⟨θ, hθ⟩ := fnParts_inv hυ
  show Post P D K F l Γ r _ R _ _ ((eval D Copy.memory n f (ρ, w)).bind fun g s =>
    (Eval.args (eval D Copy.memory n) as s).bind fun us s =>
      Eval.callAs D Copy.memory (eval D Copy.memory n) false g us s)
  refine (h K F l f _ Γ r pc a ρ w R wd h₁ ha.left.left.left.left e hb hw).bind (Nat.le_refl r) ?_
  intro g ρ₁ w₁ R₁ wd₁ hg e₁ _ hw₁
  rw [InReg, hθ] at hg
  obtain ⟨k, L, vs, ws, hv, hps, hres, hu, hk, hvc, hvs, hvw, hreps⟩ := hg.fn_inv
  refine (args_post h as h₂ ha.left.left.left.right e₁ hb.next hw₁).low (Nat.le_succ r) ?_
  intro us ρ₂ w₂ R₂ wd₂ hus e₂ k₂ hw₂
  have hu₂ : look R₂ r = .node (.num (.ofNat (k + 1)) :: ws) := by
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]; exact hu
  rcases hv.calls (eval D Copy.memory n) us (ρ₂, w₂) with hst | ⟨captured, hnm, hcv, hcall⟩
  · rw [hst]; exact .inr trivial
  rw [hcall]
  subst hcv
  have hsig : (paramsOf ps).map Param.sig = L.params.map Param.sig := by
    rw [hps, paramsOf, List.map_map]
    exact List.map_id'' (fun _ => rfl) ps
  have hlp : L.params.length = ps.length := by simpa using congrArg List.length hps
  let R₃ := put (put R₂ t (.num 0)) t (.num (.ofNat (k + 1)))
  have h₃ : ∀ y, y ≠ t → look R₃ y = look R₂ y := fun y hy =>
    (Builds.look_put_ne _ _ hy).trans (Builds.look_put_ne _ _ hy)
  have s : Star P (K.at (pc + a.length + b.length) R₂ wd₂) (K.at q R₃ wd₂) := by
    rw [← hq]
    exact (Star.num c₁.head).trans (.part (k := 0) c₁.tail.head
      ((Builds.look_put_ne _ _ (by omega : r ≠ t)).trans hu₂) (Builds.look_put_same ..)
      (slot_ofNat (k := 0) (by decide) (by simp)))
  have hd := dispatch_post (F := F) (l := l) (wd := wd₂) (en := en) h ht hv.code hD hn hnm
    (by simpa using hvw) (by simpa using hvs) hreps (by omega : r + 1 + L.params.length ≤ t) hb hw₂
    (callees D ps υ) (R := R₃) callees_code (mem_callees hv.code hps hres) c₂
    (Builds.look_put_same ..) ((h₃ r (by omega)).trans hu₂)
    ((hus.sigs hsig).same fun y _ hy => h₃ y (by omega))
    (e₂.same fun q hq _ => h₃ _ (by have := hb.lt q hq; omega))
  refine (hd.from s (fun y hy _ => h₃ y (by omega)) (Nat.le_succ r)).finish ?_
  intro v ρ₃ w₃ R₄ wd₄ hv₄ e₄ _
  have keep : ∀ y < r, look (put (put R₄ (r + 1) default) r (look R₄ (r + 1))) y = look R₄ y :=
    fun y hy => (Builds.look_put_ne _ _ (by omega : y ≠ r)).trans
      (Builds.look_put_ne _ _ (by omega : y ≠ r + 1))
  refine ⟨_, .move c₃, ?_, e₄.same fun q hq _ => keep _ (hb.lt q hq), fun y hy _ => keep y hy⟩
  simp only [InReg, Builds.look_put_same]
  exact hv₄.expected (hres ▸ hτ)

end Translate

end Counts

end Stilt
