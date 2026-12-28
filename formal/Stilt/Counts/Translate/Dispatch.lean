import Stilt.Counts.Translate.Call

/-!
# A call of a function value

`dispatch_post`: the instructions that test a function's number come to the call of that function,
with what the value captured and the arguments. The value's type says which functions it can be.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Known} {K : Site} {F : Fn} {l : Exits} {Γ : Slots}
  {r t pc n q en : Nat} {R : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {xs ios : List Nat}

theorem loads_length (r t : Nat) : ∀ m i, (loads r t i m).length = 2 * m
  | 0, _ => rfl
  | m + 1, i => by simp only [loads, List.length_cons, loads_length r t m]; omega

/-- **The parts after a function's number** go to the registers from `t + 1 + i` on. -/
theorem loads_star {ws : List Val} (hrt : r < t) : ∀ (m i : Nat) {pc : Nat} {R : List Val},
    CodeAt P K.fn pc (loads r t i m) → look R r = .node ws → i + m < ws.length → i + m < most →
      ∃ R', Star P (K.at pc R wd) (K.at (pc + 2 * m) R' wd) ∧
        (∀ j < m, look R' (t + 1 + i + j) = ws.getD (i + 1 + j) default) ∧
        ∀ y, y ≠ t → (y < t + 1 + i ∨ t + 1 + i + m ≤ y) → look R' y = look R y
  | 0, _, _, R, _, _, _, _ => ⟨R, .refl _, by simp, fun _ _ _ => rfl⟩
  | m + 1, i, pc, R, hc, hr, hl, hm => by
    let R₁ := put R t (.num (.ofNat (i + 1)))
    let R₂ := put R₁ (t + 1 + i) (ws.getD (i + 1) default)
    have h₂ : ∀ y, y ≠ t → y ≠ t + 1 + i → look R₂ y = look R y := fun y h h' =>
      (Builds.look_put_ne _ _ h').trans (Builds.look_put_ne _ _ h)
    have s₁ : Star P (K.at pc R wd) (K.at (pc + 1) R₁ wd) := .num hc.head
    have s₂ : Star P (K.at (pc + 1) R₁ wd) (K.at (pc + 1 + 1) R₂ wd) :=
      .part hc.tail.head ((Builds.look_put_ne _ _ (by omega : r ≠ t)).trans hr)
        (Builds.look_put_same ..) (slot_ofNat (by omega) (by omega))
    obtain ⟨R', s, h₃, h₄⟩ := loads_star hrt m (i + 1) hc.tail.tail
      ((h₂ r (by omega) (by omega)).trans hr) (by omega) (by omega)
    refine ⟨R', ?_, fun j hj => ?_, fun y h h' => ?_⟩
    · rw [show pc + 2 * (m + 1) = pc + 1 + 1 + 2 * m by omega]
      exact (s₁.trans s₂).trans s
    · cases j with
      | zero => exact (h₄ _ (by omega) (.inl (by omega))).trans (Builds.look_put_same ..)
      | succ j =>
        have := h₃ j (by omega)
        rwa [show t + 1 + (i + 1) + j = t + 1 + i + (j + 1) by omega,
          show i + 1 + 1 + j = i + 1 + (j + 1) by omega] at this
    · exact (h₄ y h (by omega)).trans (h₂ y h (by omega))

theorem dispatch_length (r t : Nat) (xs ios : List Nat) (en en' : Nat) :
    ∀ (cs : List (Lam × Nat)) (q : Nat),
      (dispatch r t xs ios en cs q).length = (dispatch r t xs ios en' cs q).length
  | [], _ => rfl
  | (L, k) :: cs, q => by
    simp only [dispatch, List.length_append, List.length_cons, dispatch_length r t xs ios en en' cs]

theorem ofNat_inj {a b : Nat} (ha : a < most) (hb : b < most) (h : Int64.ofNat a = Int64.ofNat b) :
    a = b := by
  have h₁ := congrArg Int64.toInt h
  rw [Int64.toInt_ofNat_of_lt (by unfold most at ha; omega),
    Int64.toInt_ofNat_of_lt (by unfold most at hb; omega)] at h₁
  exact Int.ofNat_inj.1 h₁

/-- **The search for the number of a function** comes to the function's call. -/
theorem dispatch_post (hsim : Sim P D n) (ht : Table P D) {k : Nat} {L : Lam} {ws : List Val}
    {captured : List (Name × Value)} {as : List Passed} (hk : D.codes[k]? = some L)
    (hD : D.codes.length < most) (hn : ios.Nodup) (hnm : captured.map (·.1) = L.caps.map (·.1))
    (hl : captured.length = ws.length) (hs : captured.length < most)
    (hcap : ∀ (i : Nat) τ v w, (L.caps.map (·.2))[i]? = some τ →
      (captured.map (·.2))[i]? = some v → ws[i]? = some w → Rep D τ v w)
    (htp : r + 1 + L.params.length ≤ t) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    ∀ (cs : List (Lam × Nat)) {q : Nat} {R : List Val},
      (∀ p ∈ cs, D.codes[p.2]? = some p.1) → (L, k) ∈ cs →
      CodeAt P K.fn q (dispatch r t xs ios en cs q) → look R t = .num (.ofNat (k + 1)) →
      look R r = .node (.num (.ofNat (k + 1)) :: ws) →
      Passes D Γ R L.params (r + 1) as xs ios → Env D R ρ Γ →
      Post P D K F l Γ (r + 1) en R (InReg D L.result (r + 1)) (K.at q R wd)
        (Eval.invoke Copy.memory captured L.params as (eval D Copy.memory n L.body) (ρ, w))
  | [], _, _, _, hm, _, _, _, _, _ => by simp at hm
  | (M, j) :: cs, q, R, hcs, hm, hc, hr, hv, hp, e => by
    have hj : j < D.codes.length :=
      (List.getElem?_eq_some_iff.1 (hcs _ List.mem_cons_self)).1
    have hk' : k < D.codes.length := (List.getElem?_eq_some_iff.1 hk).1
    have hcl : captured.length = L.caps.length := by simpa using congrArg List.length hnm
    have c₁ := hc.left.left.left
    have c₂ := hc.left.left.right.cast (pc' := q + 2) (by simp)
    have c₃ := hc.left.right.cast (pc' := q + 2 + 2 * M.caps.length) (by
      simp only [List.length_append, List.length_cons, List.length_nil, loads_length]; omega)
    have c₄ := hc.right.cast (pc' := q + (2 + 2 * M.caps.length + 2)) (by
      simp only [List.length_append, List.length_cons, List.length_nil, loads_length])
    let z : Int64 := if Int64.ofNat (k + 1) = Int64.ofNat (j + 1) then 0 else 1
    let R₁ := put R (t + 1) (.num z)
    have h₁ : ∀ y, y ≠ t + 1 → look R₁ y = look R y := fun y h => Builds.look_put_ne _ _ h
    have s₁ : Star P (K.at q R wd) (K.at (q + 1) R₁ wd) :=
      .op (ns := [.ofNat (k + 1)]) c₁.head (by simp [hr]) rfl
    have s₂ := Star.branch (wd := wd) (R := R₁) (n := z) c₁.tail.head (Builds.look_put_same ..)
    have hpar : ∀ y, r + 1 ≤ y → y < r + 1 + L.params.length → y ≠ t + 1 := by intros; omega
    by_cases hkj : k = j
    · subst hkj
      have hz : z = 0 := ite_eq_left rfl
      rw [ite_eq_left hz] at s₂
      obtain rfl : L = M := Option.some.inj (hk.symm.trans (hcs _ List.mem_cons_self))
      obtain ⟨R₂, s₃, h₃, h₄⟩ := loads_star (wd := wd) (by omega : r < t + 1) L.caps.length 0
        (R := R₁) c₂ ((h₁ r (by omega)).trans hv) (by simp only [List.length_cons]; omega)
        (by omega)
      have low : ∀ y < t + 1, look R₂ y = look R y := fun y hy =>
        (h₄ y (by omega) (.inl (by omega))).trans (h₁ y (by omega))
      refine Post.from (r' := r + 1) (R' := R₂) ?_ ((s₁.trans s₂).trans s₃)
        (fun y hy _ => low y (by omega)) (Nat.le_refl _)
      have hp₂ := hp.same (R' := R₂) fun y _ h => low y (by omega)
      have e₂ : Env D R₂ ρ Γ := e.same fun q hq _ => low _ (by have := hb.lt q hq; omega)
      refine Post.finish (invoke_post (cs := List.range' (t + 2) L.caps.length) hsim ht hk c₃.head
        hp₂ hn (List.nodup_range' ..) (fun y hy => ?_) (List.length_range' ..) hnm
        (fun i τ v y hτ hu hy => ?_) e₂ hb.next hw) fun v _ _ R' _ hv' e' _ =>
          ⟨R', .jump c₃.tail.head, hv', e', .refl⟩
      · have hy := List.mem_range'_1.1 hy
        refine ⟨fun hx => ?_, by omega⟩
        rcases hp.upper y hx with h | h
        · obtain ⟨x, s, hx, he⟩ := hp.slots y h
          have := hb.lt _ (mem_of_lookup' hx)
          simp only at this; omega
        · omega
      · obtain ⟨hi, hy⟩ := List.getElem?_eq_some_iff.1 hy
        rw [List.length_range'] at hi
        rw [List.getElem_range', Nat.one_mul] at hy
        have hw' : ws[i]? = some (ws.getD i default) := getD_eq (by omega)
        have := h₃ i hi
        rw [show t + 1 + 1 + 0 + i = y by omega, show 0 + 1 + i = i + 1 by omega,
          List.getD_cons_succ] at this
        rw [this]; exact hcap i τ v _ hτ hu hw'
    · have hz : z = 1 := ite_eq_right fun h =>
        hkj (Nat.succ_inj.1 (ofNat_inj (by omega) (by omega) h))
      rw [ite_eq_right (by rw [hz]; decide)] at s₂
      refine Post.from (r' := r + 1) (R' := R₁) ?_ (s₁.trans s₂) (fun y hy _ => h₁ y (by omega))
        (Nat.le_refl _)
      refine dispatch_post hsim ht hk hD hn hnm hl hs hcap htp hb hw cs
        (fun p hp => hcs p (List.mem_cons_of_mem _ hp))
        ((List.mem_cons.1 hm).resolve_left fun h => hkj (Prod.mk.inj h).2) c₄
        ((h₁ t (by omega)).trans hr) ((h₁ r (by omega)).trans hv)
        (hp.same fun y h h' => h₁ y (hpar y h h'))
        (e.same fun q hq _ => h₁ _ (by have := hb.lt q hq; omega))

/-- A call of a function value is stuck, or is the call of its function. -/
theorem Called.calls {k : Nat} {L : Lam} {v : Value} {vs : List Value} (h : Called D k L v vs)
    (run : Expr → Eval Copy.State Value) (as : List Passed) (s : Copy.State) :
    Eval.callAs D Copy.memory run false v as s = .stuck ∨ ∃ captured : List (Name × Value),
      captured.map (·.1) = L.caps.map (·.1) ∧ captured.map (·.2) = vs ∧
        Eval.callAs D Copy.memory run false v as s =
          Eval.invoke Copy.memory captured L.params as (run L.body) s := by
  unfold Eval.callAs
  split
  · exact .inl rfl
  · cases h with
    | @function d _ hf ht hr =>
      have hbody : (d.body.substTys (d.typeArgs [])).substRows (d.rowParams.zip []) = d.body := by
        simp only [FnDecl.typeArgs, ht, hr, List.map_nil, List.zip_nil_left, Expr.substTys_nil,
          Expr.substRows_nil]
      exact .inr ⟨[], rfl, rfl, by simp only [Eval.call, hf, hbody, lamOf]⟩
    | @closure _ captured _ _ hn => exact .inr ⟨captured, hn, rfl, rfl⟩

theorem mem_callees {ps : List (Mode × Ty)} {σ : Ty} {k : Nat} {L : Lam}
    (hk : D.codes[k]? = some L) (hp : L.params.map Param.sig = ps) (hσ : L.result = σ) :
    (L, k) ∈ callees D ps σ :=
  List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hk, decide_eq_true ⟨hp, hσ⟩⟩

theorem callees_code {ps : List (Mode × Ty)} {σ : Ty} : ∀ p ∈ callees D ps σ,
    D.codes[p.2]? = some p.1 := fun _ hp =>
  List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hp).1

end Translate

end Counts

end Stilt
