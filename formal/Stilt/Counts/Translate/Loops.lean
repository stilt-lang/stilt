import Stilt.Counts.Translate.Values

/-!
# Loops

The code of a `while`, of a `loop` and of a `for`. The turns of a `for` go through a list by the
position of each element, which is an `i64`: a list of 2^63 elements, which no machine holds, ends
the run at its length (`Vast`).
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {n : Nat} {F : Fn} {l : Exits} {K : Site}
  {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World} {τ : Ty}

/-- A `while`, whose turns go back to its first instruction. -/
theorem while_case (h : Sim P D n) {c b : Expr}
    (hc : comp D F (.while c b) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.while c b) (ρ, w)) := by
  have again := fun ρ w R wd => h K F l (.while c b) τ Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨cc, h₁, cb, h₂, rfl, rfl⟩ := hc
  generalize hen : pc + 2 + cc.length + 2 + cb.length + 1 = en at ha again ⊢
  have hlen : pc + ([Instr.jump (pc + 2), Instr.jump en] ++ cc ++
      [Instr.branch r (pc + 2 + cc.length + 2), Instr.jump en] ++ cb ++ [Instr.jump pc] ++
      [Instr.num r 0]).length =
      en + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen] at again ⊢
  have h0 := ha.left.left.left.left.left
  have hcc := ha.left.left.left.left.right.cast (pc' := pc + 2) (by simp)
  have hbr := ha.left.left.left.right.cast (pc' := pc + 2 + cc.length) (by simp; omega)
  have hcb := ha.left.left.right.cast (pc' := pc + 2 + cc.length + 2) (by simp; omega)
  have hj := (ha.left.right.cast (pc' := pc + 2 + cc.length + 2 + cb.length) (by simp; omega)).head
  have hnum := (ha.right.cast (pc' := en) (by simp; omega)).head
  have hend : ∀ {R₁ wd₁}, Star P (K.at en R₁ wd₁) (K.at (en + 1) (put R₁ r (.num 0)) wd₁) :=
    .num hnum
  show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory n c (ρ, w)).bind Eval.asBool).bind
    fun t s => (if t then (do
      if ← Eval.turn (eval D Copy.memory n b) then eval D Copy.memory n (.while c b)
      else pure .unit) else pure .unit : Eval Copy.State Value) s)
  refine Post.assoc ?_
  refine Post.from (r' := r) ?_ (.jump h0.head) .refl (Nat.le_refl _)
  refine (h K F l c .bool Γ r _ cc ρ w R wd h₁ hcc e hb hw).bind (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  refine Post.bool hv fun t ht => ?_
  have hs := Star.branch (wd := wd₁) hbr.head ht
  cases t with
  | false =>
    refine Post.ends (hs.trans ((Star.jump hbr.tail.head).trans hend)) ?_
      (e₁.put hb (Nat.le_refl _) _) (.put (Nat.le_refl _) _) hw₁
    simp only [InReg, Builds.look_put_same]; exact .unit
  | true =>
    refine Post.from (r' := r) ?_ hs .refl (Nat.le_refl _)
    exact turn_post (h K F (some (pc + 1), some pc) b _ Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ hcb e₁ hb hw₁)
      (fun _ h => ⟨(Option.some.inj h).symm, rfl⟩) (Nat.le_refl r) hj
      ⟨_, (Star.jump h0.tail.head).trans hend, Builds.look_put_same .., fun y hy =>
        Builds.look_put_ne _ _ (Nat.ne_of_lt hy)⟩ hb
      fun ρ' w' R' wd' e' _ hw' => again ρ' w' R' wd' e' hb hw'

/-- A `loop`. -/
theorem loop_case (h : Sim P D n) {b : Expr} (hc : comp D F (.loop b) τ Γ r l pc = some code)
    (ha : CodeAt P K.fn pc code) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.loop b) (ρ, w)) := by
  have again := fun ρ w R wd => h K F l (.loop b) τ Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨cb, h₂, rfl⟩ := hc
  generalize hen : pc + 2 + cb.length + 1 = en at ha again ⊢
  have hlen : pc + ([Instr.jump (pc + 2), Instr.jump en] ++ cb ++ [Instr.jump pc] ++
      [Instr.num r 0]).length = en + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen] at again ⊢
  have h0 := ha.left.left.left
  have hcb := ha.left.left.right.cast (pc' := pc + 2) (by simp)
  have hj := (ha.left.right.cast (pc' := pc + 2 + cb.length) (by simp; omega)).head
  have hnum := (ha.right.cast (pc' := en) (by simp; omega)).head
  refine Post.from (r' := r) ?_ (.jump h0.head) .refl (Nat.le_refl _)
  exact turn_post (h K F (_, some pc) b _ Γ r _ cb ρ w R wd h₂ hcb e hb hw)
    (fun _ h => by obtain ⟨h₁, h₂⟩ := ensure_some.1 h; exact ⟨(Option.some.inj h₂).symm, h₁⟩)
    (Nat.le_refl r) hj
    ⟨_, (Star.jump h0.tail.head).trans (.num hnum), Builds.look_put_same .., fun y hy =>
      Builds.look_put_ne _ _ (Nat.ne_of_lt hy)⟩ hb
    fun ρ' w' R' wd' e' _ hw' => again ρ' w' R' wd' e' hb hw'

/-! ## `for` -/

theorem turn_unbind {σ : Type} (M : Memory σ) (o : Outcome σ Value) :
    o.turn.unbind M = (o.unbind M).turn := by
  induction o with
  | jumped j => cases j <;> rfl
  | performed op v s k ih =>
    simp only [Outcome.turn, Outcome.unbind]
    congr 1; funext w x; exact ih w x
  | _ => rfl

theorem toInt_ofNat' {k : Nat} (h : k < 2 ^ 63) : (Int64.ofInt k).toInt = k :=
  Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- The head of a turn, after `k` elements: the position of the next in `r + 1`, and whether there
is one. -/
theorem head_star {q en k m : Nat} (ha : CodeAt P K.fn q (turnHead q en r)) (hk : k ≤ m)
    (hm : m < 2 ^ 63) (h₁ : look R (r + 1) = .num (.ofInt (k - 1)))
    (h₂ : look R (r + 2) = .num (.ofInt m)) :
    Star P (K.at q R wd) (K.at (if k < m then q + 6 else q + 5)
      (put (put R (r + 1) (.num (.ofInt k))) (r + 3) (.num (if k < m then 1 else 0))) wd) := by
  have hk' : (Int64.ofInt ((k : Int) - 1)).toInt = k - 1 :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have s₁ : Star P (K.at (q + 2) R wd) (K.at (q + 3) (put R (r + 1) (.num (.ofInt k))) wd) :=
    .op (ns := [.ofInt (k - 1)]) ha.tail.tail.head (by simp [h₁]) (by
      simp only [after, hk', Int.sub_add_cancel])
  have h₃ : look (put R (r + 1) (.num (.ofInt k))) (r + 2) = .num (.ofInt m) :=
    (Builds.look_put_ne _ _ (by omega : r + 2 ≠ r + 1)).trans h₂
  have s₂ := Star.op (wd := wd) (R := put R (r + 1) (.num (.ofInt k)))
    (ns := [.ofInt k, .ofInt m]) (n := if k < m then 1 else 0)
    ha.tail.tail.tail.head (by simp [h₃, Builds.look_put_same]) (by
      simp only [under, toInt_ofNat' hm, toInt_ofNat' (Nat.lt_of_le_of_lt hk hm), Int.ofNat_lt])
  have s₃ := Star.branch (wd := wd) ha.tail.tail.tail.tail.head (Builds.look_put_same
    (put R (r + 1) (.num (.ofInt k))) (r + 3) (.num (if k < m then 1 else 0)))
  refine (((Star.jump ha.head).trans s₁).trans s₂).trans ?_
  by_cases h : k < m
  · simpa only [h, ite_true, show ¬ (1 : Int64) = 0 by decide, ite_false] using s₃
  · simpa only [h, ite_true, ite_false] using s₃

/-- **The turns of a `for`** from the first instruction of a turn, after `k` elements. -/
theorem turns_post (h : Sim P D n) {x : Name} {σ τ' : Ty} {b : Expr} {cb : List Instr}
    {q en fin : Nat} {vs : List Value} {ws : List Val} (hlen : ws.length < 2 ^ 63)
    (hl : vs.length = ws.length)
    (hs : ∀ (i : Nat) v w, vs[i]? = some v → ws[i]? = some w → Rep D σ v w)
    (hcb : comp D F b τ' ((x, ⟨r + 3, σ⟩) :: Γ) (r + 4) (some (q + 1), some q)
      (q + 7) = some cb)
    (ha : CodeAt P K.fn q (turnHead q en r ++ cb ++ [.jump q]))
    (hend : ∀ {R₁ wd₁}, ∃ R₂, Star P (K.at en R₁ wd₁) (K.at fin R₂ wd₁) ∧ look R₂ r = .num 0 ∧
      ∀ y < r, look R₂ y = look R₁ y) (hb : Below F.outs Γ r) :
    ∀ (us : List Value) (k : Nat) {ρ : List (Name × Value)} {w : Stilt.World} {R : List Val}
      {wd : World}, vs.drop k = us → k ≤ vs.length → look R r = .node ws →
      look R (r + 1) = .num (.ofInt (k - 1)) → look R (r + 2) = .num (.ofInt ws.length) →
      Env D R ρ Γ → w.out = text wd.out →
      Post P D K F l Γ r fin R (InReg D .unit r) (K.at q R wd)
        ((Eval.forEach (fun v => Eval.withVar Copy.memory x v
          (Eval.turn (eval D Copy.memory n b))) us (ρ, w)).bind fun _ s => .done Value.unit s) := by
  have hj := (ha.right.cast (pc' := q + 7 + cb.length) (by simp [turnHead]; omega)).head
  have hcode := ha.left.right.cast (pc' := q + 7) (by simp [turnHead])
  have hh := ha.left.left
  intro us
  induction us with
  | nil =>
    intro k ρ w R wd hd hk h₀ h₁ h₂ e hw
    have hk' : ¬ k < ws.length := by have := List.drop_eq_nil_iff.1 hd; omega
    have s := head_star (wd := wd) hh (hl ▸ hk) hlen h₁ h₂
    rw [ite_eq_right hk', ite_eq_right hk'] at s
    obtain ⟨R₂, s₂, hz, hR₂⟩ := hend (R₁ := put (put R (r + 1) (.num (.ofInt k))) (r + 3) (.num 0))
      (wd₁ := wd)
    have low : ∀ y < r, look R₂ y = look R y := fun y hy => (hR₂ y hy).trans
      ((Builds.look_put_ne _ _ (by omega : y ≠ r + 3)).trans
        (Builds.look_put_ne _ _ (by omega : y ≠ r + 1)))
    refine Post.ends ((s.trans (.jump hh.tail.tail.tail.tail.tail.head)).trans s₂) ?_
      (e.same fun q hq _ => low _ (hb.lt q hq)) (fun y hy _ => low y hy) hw
    simp only [InReg, hz]; exact .unit
  | cons v us ih =>
    intro k ρ w R wd hd hk h₀ h₁ h₂ e hw
    have hkv : vs[k]? = some v := by
      have := List.getElem?_drop (xs := vs) (i := k) (j := 0)
      rw [hd] at this; simpa using this.symm
    have hk' : k < ws.length := hl ▸ (List.getElem?_eq_some_iff.1 hkv).1
    have s := head_star (wd := wd) hh (hl ▸ hk) hlen h₁ h₂
    rw [ite_eq_left hk', ite_eq_left hk'] at s
    let R₁ := put (put R (r + 1) (.num (.ofInt k))) (r + 3) (.num 1)
    have hR₁ : ∀ y, y ≠ r + 1 → y ≠ r + 3 → look R₁ y = look R y := fun y h h' =>
      (Builds.look_put_ne _ _ h').trans (Builds.look_put_ne _ _ h)
    have hi : look R₁ (r + 1) = .num (.ofInt k) :=
      (Builds.look_put_ne _ _ (by omega : r + 1 ≠ r + 3)).trans (Builds.look_put_same ..)
    have hslot : slot? (.ofInt k) ws.length = some k := by
      unfold slot?
      rw [toInt_ofNat' (Nat.lt_trans hk' hlen)]
      simp [hk']
    have s₁ := Star.part (wd := wd) (R := R₁) hh.tail.tail.tail.tail.tail.tail.head
      ((hR₁ r (by omega) (by omega)).trans h₀) hi hslot
    let R₂ := put R₁ (r + 3) (ws.getD k default)
    have hR₂ : ∀ y, y ≠ r + 1 → y ≠ r + 3 → look R₂ y = look R y := fun y h h' =>
      (Builds.look_put_ne _ _ h').trans (hR₁ y h h')
    have hi₂ : look R₂ (r + 1) = .num (.ofInt k) :=
      (Builds.look_put_ne _ _ (by omega : r + 1 ≠ r + 3)).trans hi
    have e₂ : Env D R₂ ((x, v) :: ρ) ((x, ⟨r + 3, σ⟩) :: Γ) := by
      refine .cons (.inr ?_) (e.same fun q hq _ => ?_)
      · show Rep D σ v (look R₂ (r + 3))
        rw [show look R₂ (r + 3) = ws.getD k default from Builds.look_put_same ..]
        exact hs k v _ hkv (getD_eq hk')
      · have := hb.lt q hq
        exact hR₂ _ (by omega) (by omega)
    have body := (h K F (some (q + 1), some q) b τ' _ (r + 4) (q + 7) cb ((x, v) :: ρ) w R₂ wd hcb
      hcode e₂ (hb.next.next.next.bind x σ) hw).pop (r := r + 3) (Nat.le_refl _) (Nat.le_succ _)
    have := turn_post (l := l) (r := r) body (fun _ h => ⟨(Option.some.inj h).symm, rfl⟩)
      (Nat.le_add_right r 3) hj
      (by
        intro R₁ wd₁
        obtain ⟨R₂, s₂, h₁, h₂⟩ := hend (R₁ := R₁) (wd₁ := wd₁)
        exact ⟨R₂, (Star.jump hh.tail.head).trans s₂, h₁, h₂⟩) hb
      (next := fun s => (Eval.forEach (fun v => Eval.withVar Copy.memory x v
          (Eval.turn (eval D Copy.memory n b))) us s).bind fun _ s => .done Value.unit s)
      fun ρ' w' R' wd' e' k' hw' => by
        have keep : ∀ y, y = r ∨ y = r + 1 ∨ y = r + 2 → look R' y = look R₂ y := fun y hy =>
          k' y (by omega) fun q hq => by have := hb.lt q hq; omega
        refine ih (k + 1) (by rw [← List.drop_drop, hd]; rfl) (by omega) ?_ ?_ ?_ e' hw'
        · rw [keep r (.inl rfl), hR₂ r (by omega) (by omega)]; exact h₀
        · rw [keep _ (.inr (.inl rfl)), hi₂]; congr 2; omega
        · rw [keep _ (.inr (.inr rfl)), hR₂ _ (by omega) (by omega)]; exact h₂
    refine Post.from (r' := r) ?_ (s.trans s₁) (fun y hy _ => hR₂ y (by omega) (by omega))
      (Nat.le_refl _)
    rw [← turn_unbind] at this
    show Post P D K F l Γ r fin R₂ _ _ ((((eval D Copy.memory n b ((x, v) :: ρ, w)).turn.unbind
      Copy.memory).bind fun t s => (if t then Eval.forEach (fun v => Eval.withVar Copy.memory x v
        (Eval.turn (eval D Copy.memory n b))) us else pure () : Eval Copy.State Unit) s).bind
        fun _ s => .done Value.unit s)
    refine Post.assoc ?_
    refine cast ?_ this
    congr 1; congr 1; funext t s; cases t <;> rfl

/-- A `for` over a list. -/
theorem for_case (h : Sim P D n) {x : Name} {σ : Ty} {i b : Expr}
    (hc : comp D F (.for x σ i b) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.for x σ i b) (ρ, w)) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨a, h₁, cb, h₂, rfl, rfl⟩ := hc
  generalize hq : pc + a.length + 2 = q at ha h₂ ⊢
  generalize hen : q + 7 + cb.length + 1 = en at ha ⊢
  have hlen : pc + (a ++ [Instr.len (r + 2) r, Instr.num (r + 1) (.ofInt (-1))] ++
      (turnHead q en r ++ cb ++ [Instr.jump q]) ++ Instr.num r 0 :: clears r 3).length =
      en + 4 := by
    simp only [turnHead, clears, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range']; omega
  rw [hlen]
  have hl₁ := ha.left.left.right
  have hl₂ := ha.left.right.cast (pc' := q) (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have hl₃ := ha.right.cast (pc' := en) (by
    simp only [turnHead, List.length_append, List.length_cons, List.length_nil]; omega)
  have hend : ∀ {R₁ wd₁}, ∃ R₂, Star P (K.at en R₁ wd₁) (K.at (en + 4) R₂ wd₁) ∧
      look R₂ r = .num 0 ∧ ∀ y < r, look R₂ y = look R₁ y := by
    intro R₁ wd₁
    obtain ⟨R₂, s, hR₂⟩ := Star.clears (P := P) (K := K) (wd := wd₁) 3 (r + 1)
      (R := put R₁ r (.num 0)) hl₃.tail
    exact ⟨R₂, (Star.num hl₃.head).trans s, (hR₂ r (Nat.lt_succ_self r)).trans
      (Builds.look_put_same ..), fun y hy => (hR₂ y (Nat.lt_succ_of_lt hy)).trans
        (Builds.look_put_ne _ _ (Nat.ne_of_lt hy))⟩
  show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory n i (ρ, w)).bind Eval.asList).bind
    fun vs s => (Eval.forEach (fun v => Eval.withVar Copy.memory x v
      (Eval.turn (eval D Copy.memory n b))) vs s).bind fun _ s => .done Value.unit s)
  refine Post.assoc ?_
  refine (h K F l i (.list σ) Γ r pc a ρ w R wd h₁ ha.left.left.left e hb hw).bind
    (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  obtain ⟨vs, ws, rfl, hu, hl, hs⟩ := hv.list_inv
  by_cases hbig : ws.length < 2 ^ 63
  · let R₂ := put (put R₁ (r + 2) (.num (.ofNat ws.length))) (r + 1) (.num (.ofInt (-1)))
    have s : Star P (K.at (pc + a.length) R₁ wd₁) (K.at q R₂ wd₁) := by
      rw [← hq]
      exact (Star.len hl₁.head hu hbig).trans (.num hl₁.tail.head)
    have hR₂ : ∀ y, y ≠ r + 1 → y ≠ r + 2 → look R₂ y = look R₁ y := fun y h h' =>
      (Builds.look_put_ne _ _ h).trans (Builds.look_put_ne _ _ h')
    refine Post.from (r' := r) ?_ s (fun y hy _ => hR₂ y (by omega) (by omega)) (Nat.le_refl _)
    refine turns_post h hbig hl hs h₂ hl₂ hend hb vs 0 rfl (Nat.zero_le _) ?_ ?_ ?_
      (e₁.same fun q hq _ => ?_) hw₁
    · exact (hR₂ r (by omega) (by omega)).trans hu
    · exact Builds.look_put_same ..
    · exact (Builds.look_put_ne _ _ (by omega : r + 2 ≠ r + 1)).trans (Builds.look_put_same ..)
    · have := hb.lt q hq
      exact hR₂ _ (by omega) (by omega)
  · exact .inl (.len hl₁.head hu hbig)

end Translate

end Counts

end Stilt
