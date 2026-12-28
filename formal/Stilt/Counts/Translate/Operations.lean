import Stilt.Counts.Translate.Star

/-!
# The code of each operation

`op_post`: the instructions of an operation leave in its first register what stands for the value
that it gives, or stop with the panic that it ends in.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {K : Site} {F : Fn} {l : Option (Nat × Nat)} {Γ : Slots}
  {r n pc mid fin : Nat} {R R' : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {vs : List Value} {v : Value} {u : Val} {σ τ : Ty} {τs gs : List Ty} {α : Type}
  {V : α → List Val → Prop}

/-- What the code leaves in its register. -/
abbrev InReg (D : Decls) (τ : Ty) (r : Nat) : Value → List Val → Prop := fun v R =>
  Rep D τ v (look R r)

/-- An expression that has ended, where it is. -/
theorem Post.here {v : α} (hv : V v R) (e : Env D R ρ Γ) (hw : w.out = text wd.out) :
    Post P D K F l Γ r pc R V (K.at pc R wd) (.done v (ρ, w)) :=
  ⟨R, wd, .refl _, hv, e, .refl, hw⟩

/-- An expression that has ended, some instructions further. -/
theorem Post.ends {v : α} (s : Star P (K.at pc R wd) (K.at fin R' wd)) (hv : V v R')
    (e : Env D R' ρ Γ) (k : Keeps Γ r R R') (hw : w.out = text wd.out) :
    Post P D K F l Γ r fin R V (K.at pc R wd) (.done v (ρ, w)) := ⟨R', wd, s, hv, e, k, hw⟩

/-- One instruction that sets the register. -/
theorem set_post (s : Star P (K.at pc R wd) (K.at (pc + 1) (put R r u) wd)) (hv : Rep D τ v u)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D τ r) (K.at pc R wd) (.done v (ρ, w)) :=
  .ends s (by simp only [InReg, Builds.look_put_same]; exact hv) (e.put hb (Nat.le_refl _) _)
    (.put (Nat.le_refl _) _) hw

/-! ## Numbers -/

theorem map_ok_inv {A B E : Type} {f : A → B} {x : Except E A} {b : B} (h : f <$> x = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem ofInt_toInt {n : Int} (h : IntTy.i64.Contains n) : (Int64.ofInt n).toInt = n := by
  have h₁ : IntTy.i64.min = -2 ^ 63 := by decide
  have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
  obtain ⟨hl, hh⟩ := h
  rw [h₁] at hl; rw [h₂] at hh
  exact Int64.toInt_ofInt_of_le hl (by omega)

theorem check_ok {k : IntTy} {a b : Int} (h : k.check a = .ok b) : b = a ∧ k.Contains b := by
  unfold IntTy.check at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem arith_contains {o : Arith} {a b c : Int} (h : IntTy.i64.arith o a b = .ok c) :
    IntTy.i64.Contains c := by
  cases o with
  | add | sub | mul => exact (check_ok h).2
  | div =>
    simp only [IntTy.arith, IntTy.within] at h
    split at h
    · split at h
      · cases h
      · exact (check_ok h).2
    · cases h
  | rem =>
    simp only [IntTy.arith, IntTy.within] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · split at h
        · cases h; exact IntTy.contains_tmod hc.1 _
        · cases h
    · cases h

/-! ## Operations on the world, and on values -/

theorem world_ok {o : Op} {w' : Stilt.World} (h : o.run vs w = .ok (v, w')) :
    Eval.world Copy.memory (o.run vs) (ρ, w) = .done v (ρ, w') := Eval.world_ok h

/-- What an operation that doesn't read the world gives, or how it stops. -/
theorem world_apply {o : Op} (h : ∀ k, o ≠ .world k) :
    Eval.world Copy.memory (o.run vs) (ρ, w) = match o.apply vs with
      | .ok v => .done v (ρ, w)
      | .error f => .fault f (ρ, w) := by
  cases ha : o.apply vs with
  | ok v => exact world_ok (by rw [Op.run_of_ne h, ha]; rfl)
  | error f => exact Eval.world_error (by rw [Op.run_of_ne h, ha]; rfl)

/-- The length of a list in the register `x`, or a panic when it is no `i64`. -/
theorem len_post {x : Nat} (hr : Rep D (.list σ) v (look R x))
    (hi : instr? P K.fn pc = some (.len r x)) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D .i64 r) (K.at pc R wd)
      (Eval.world Copy.memory ((Op.list .len).run [v]) (ρ, w)) := by
  obtain ⟨xs, ws, rfl, hu, hl, _⟩ := hr.list_inv
  have h₁ : IntTy.i64.min = -2 ^ 63 := by decide
  have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
  have ha : (Op.list .len).apply [.list xs] = .int <$> IntTy.i64.check xs.length := rfl
  rw [world_apply (by simp), ha]
  unfold IntTy.check
  by_cases hc : IntTy.i64.Contains xs.length
  · rw [ite_eq_left hc]
    have hlt : ws.length < 2 ^ 63 := by have := hc.2; rw [h₂] at this; omega
    refine set_post (Star.len hi hu hlt) ?_ e hb hw
    have := Rep.int (D := D) (.ofNat ws.length)
    rw [Int64.toInt_ofNat_of_lt hlt] at this
    rwa [hl]
  · rw [ite_eq_right hc]
    exact ⟨R, wd, .len hi hu fun hlt => hc ⟨by rw [h₁]; omega, by rw [h₂]; omega⟩, e, hw⟩

/-- A node of the values in registers, the first in `r`, which are then emptied but for `r`. -/
theorem node_star {xs : List Nat} (hc : CodeAt P K.fn pc (.node r xs :: clears r n)) :
    ∃ R', Star P (K.at pc R wd) (K.at (pc + (n + 1)) R' wd) ∧
      look R' r = .node (xs.map (look R)) ∧ ∀ y < r, look R' y = look R y := by
  obtain ⟨R', s, hR⟩ := Star.clears (P := P) (K := K) (wd := wd) n (r + 1)
    (R := put R r (.node (xs.map (look R)))) hc.tail
  refine ⟨R', ?_, ?_, fun y hy => ?_⟩
  · rw [show pc + (n + 1) = pc + 1 + n by omega]; exact (Star.node hc.head).trans s
  · rw [hR r (Nat.lt_succ_self r), Builds.look_put_same]
  · rw [hR y (Nat.lt_succ_of_lt hy), Builds.look_put_ne _ _ (Nat.ne_of_lt hy)]

/-- A value made as a node of what registers hold. -/
theorem node_post {v : Value} {xs : List Nat} (hc : CodeAt P K.fn pc (.node r xs :: clears r n))
    (hv : Rep D τ v (.node (xs.map (look R)))) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + (n + 1)) R (InReg D τ r) (K.at pc R wd) (.done v (ρ, w)) := by
  obtain ⟨R', s, h₁, h₂⟩ := node_star (R := R) (wd := wd) hc
  exact .ends s (by simp only [InReg, h₁]; exact hv) (e.same fun q hq _ => h₂ _ (hb.lt q hq))
    (fun y hy _ => h₂ y hy) hw

theorem names_positions {β γ : Type} : ∀ {xs : List β} {ys : List γ} (i : Nat),
    xs.length = ys.length → (positionsFrom i xs).map (·.1) = (positionsFrom i ys).map (·.1)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, i, h => by
    simp only [positionsFrom, List.map_cons, List.cons.injEq, true_and]
    exact names_positions (i + 1) (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem length_positions {β : Type} (xs : List β) : (positions xs).length = xs.length := by
  have := congrArg List.length (map_snd_positionsFrom 0 xs)
  simpa [positions] using this

/-- The values in registers, as a tuple. -/
theorem Holds.tuple (h : Holds D r τs vs R) :
    Rep D (.tuple τs) (.tuple vs) (.node ((List.range' r τs.length).map (look R))) := by
  refine .record (ts := positions τs) rfl (names_positions 0 h.1)
    (by rw [length_positions, h.1]; simp) fun i τ v w ht hv hw => ?_
  rw [show (positions τs).map (·.2) = τs from map_snd_positionsFrom 0 τs] at ht
  rw [show (positions vs).map (·.2) = vs from map_snd_positionsFrom 0 vs] at hv
  exact h.items i τ v w ht hv hw

/-- The values in registers, as a list. -/
theorem Holds.list (h : Holds D r (List.replicate n τ) vs R) :
    Rep D (.list τ) (.list vs) (.node ((List.range' r n).map (look R))) := by
  have hl := h.1
  rw [List.length_replicate] at hl
  refine .list (by simp [hl]) fun i v w hv hw => ?_
  have hi : i < n := hl ▸ (List.getElem?_eq_some_iff.1 hv).1
  exact h.items i τ v w (by rw [List.getElem?_replicate, ite_eq_left hi]) hv
    (by rwa [List.length_replicate])

/-- **The code of an operation** does what the operation does. -/
theorem op_post {o : Op} {c : OpCode} (ho : opSig o gs τ = some (τs, c))
    (hc : CodeAt P K.fn pc (c.instrs r τs.length)) (hr : Holds D r τs vs R) (e : Env D R ρ Γ)
    (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + (c.instrs r τs.length).length) R (InReg D τ r) (K.at pc R wd)
      (Eval.world Copy.memory (o.run vs) (ρ, w)) := by
  unfold opSig at ho
  split at ho
  · -- A tuple.
    cases ho
    have := node_post (l := l) hc hr.tuple e hb hw
    rw [world_apply (by simp), show Op.tuple.apply vs = .ok (.tuple vs) from rfl]
    simpa only [OpCode.instrs, clears, List.length_cons, List.length_map, List.length_range'] using
      this
  · -- An operation of arithmetic.
    rename_i a
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    obtain ⟨v₂, vs, rfl, h₂, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨n, rfl, hn⟩ := h₁.int_inv
    obtain ⟨m, rfl, hm⟩ := h₂.int_inv
    have hx : [r, r + 1].map (look R) = [n, m].map .num := by simp [hn, hm]
    have ha : (Op.arith a .i64).apply [.int n.toInt, .int m.toInt] =
      Scalar.value <$> (Scalar.int <$> IntTy.i64.arith a n.toInt m.toInt) := rfl
    rw [world_apply (by simp), ha]
    cases hg : IntTy.i64.arith a n.toInt m.toInt with
    | ok b =>
      refine set_post (.op (ns := [n, m]) (n := .ofInt b) hc.head hx (by simp only [hg]))
        ?_ e hb hw
      have := Rep.int (D := D) (.ofInt b)
      rwa [ofInt_toInt (arith_contains hg)] at this
    | error f =>
      cases f with
      | stuck => trivial
      | panic k => exact ⟨R, wd, .op (ns := [n, m]) hc.head hx (by simp only [hg]), e, hw⟩
  · -- A comparison.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    obtain ⟨v₂, vs, rfl, h₂, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨n, rfl, hn⟩ := h₁.int_inv
    obtain ⟨m, rfl, hm⟩ := h₂.int_inv
    rw [world_apply (by simp)]
    have hx : (List.range' r 2).map (look R) = [n, m].map .num := by simp [List.range', hn, hm]
    exact set_post (.op (ns := [n, m]) hc.head hx rfl) (.bool _) e hb hw
  · -- `!`.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨b, rfl, hn⟩ := h₁.bool_inv
    rw [world_apply (by simp)]
    have hx : (List.range' r 1).map (look R) = [if b then 1 else 0].map .num := by
      simp [List.range', hn]
    refine set_post (.op hc.head hx rfl) ?_ e hb hw
    cases b
    · exact .bool true
    · exact .bool false
  · -- An integer shown.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨n, rfl, hn⟩ := h₁.int_inv
    rw [world_apply (by simp)]
    exact Post.here (by simp only [InReg, hn]; exact .shown n) e hw
  · -- A string of one part.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨n, rfl, hn⟩ := h₁.str_inv
    have ha : Op.concat.apply [.str (toString n.toInt)] =
      .ok (.str (String.join [toString n.toInt])) := rfl
    rw [world_apply (by simp), ha]
    exact Post.here (by simp only [InReg, hn]; simpa [String.join] using Rep.shown (D := D) n) e hw
  · -- `print`.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨n, rfl, hn⟩ := h₁.str_inv
    rw [world_ok (v := .unit) (w' := { w with out := w.out ++ toString n.toInt ++ "\n" }) (by
      simp [Op.run, WorldOp.run, String.append_assoc])]
    refine ⟨_, _, (Star.print hc.head hn).trans (.num hc.tail.head), ?_,
      e.put hb (Nat.le_refl _) _, .put (Nat.le_refl _) _, ?_⟩
    · simp only [InReg, Builds.look_put_same]; exact .unit
    · simp only [text_append, hw]
  · -- `len`.
    split at ho
    · cases ho
      obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
      cases hr.nil_inv
      exact len_post h₁ hc.head e hb hw
    · cases ho
  · -- `push`.
    cases ho
    obtain ⟨v₁, vs, rfl, h₁, hr⟩ := hr.uncons
    obtain ⟨v₂, vs, rfl, h₂, hr⟩ := hr.uncons
    cases hr.nil_inv
    obtain ⟨xs, ws, rfl, hu, hl, hs⟩ := h₁.list_inv
    have ha : (Op.list .push).apply [.list xs, v₂] = .ok (.list (xs ++ [v₂])) := rfl
    rw [world_apply (by simp), ha]
    refine Post.ends ((Star.push hc.head hu).trans (.num hc.tail.head)) ?_
      ((e.put hb (Nat.le_refl _) _).put hb (Nat.le_succ _) _)
      ((Keeps.put (Nat.le_refl _) _).trans (.put (Nat.le_succ _) _) (Nat.le_refl _)) hw
    simp only [InReg]
    rw [Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self r)), Builds.look_put_same]
    refine .list (by simp [hl]) fun i a b ha hb' => ?_
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi] at ha
      rw [List.getElem?_append_left (hl ▸ hi)] at hb'
      exact hs i a b ha hb'
    · rw [List.getElem?_append_right (by omega)] at ha
      rw [List.getElem?_append_right (by omega), ← hl] at hb'
      cases hk : i - xs.length with
      | zero => rw [hk] at ha hb'; cases ha; cases hb'; exact h₂
      | succ k => rw [hk] at ha; simp at ha
  · -- A panic.
    cases ho
    cases hr.nil_inv
    rw [world_apply (by simp)]
    exact ⟨R, wd, .op (ns := []) hc.head rfl rfl, e, hw⟩
  · cases ho

end Translate

end Counts

end Stilt
