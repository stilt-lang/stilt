import Stilt.Counts.Translate.Ops

/-!
# The code of each operation

`op_post`: the instructions of an operation leave in its first register what stands for the value
that it gives, or stop with the panic that it ends in.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {K : Site} {outs : List Nat} {l : Option (Nat × Nat)} {Γ : Slots}
  {r n pc : Nat} {R : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {vs : List Value} {v : Value} {u : Val}

/-! ## The operation of each code -/

theorem map_panic_inv {A B : Type} {f : A → B} {x : Except Fault A} {k : PanicKind}
    (h : f <$> x = .error (.panic k)) : x = .error (.panic k) := by
  cases x with
  | error e => cases h; rfl
  | ok a => cases h

theorem code_node {o : Op} (ho : opCode o = some .node) : o = .tuple := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  case tuple => rfl
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
    | (cases ho; done)

theorem code_same {o : Op} (ho : opCode o = some .same) : o = .concat ∨ ∃ k, o = .showInt k := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  case showInt k => exact .inr ⟨k, rfl⟩
  case concat => exact .inl rfl
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
    | (cases ho; done)

theorem code_print {o : Op} (ho : opCode o = some .print) : o = .world (.write false true) := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done) | skip)
    | (cases ho; done)
  rename_i he; exact he

theorem code_len {o : Op} (ho : opCode o = some .len) : o = .list .len := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  all_goals first
    | (split at ho <;> first | (rename_i he; exact he) | (cases ho; done))
    | (cases ho; done)

theorem code_push {o : Op} (ho : opCode o = some .push) : o = .list .push := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  all_goals first
    | (split at ho <;> first | (rename_i he; exact he) | (cases ho; done))
    | (cases ho; done)

theorem code_fail {o : Op} {k : PanicKind} (ho : opCode o = some (.fail k)) : o = .panic k := by
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  case panic => cases ho; rfl
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
    | (cases ho; done)

theorem code_nums {o : Op} {g : List Int64 → Except PanicKind Int64}
    (ho : opCode o = some (.nums g)) (k : WorldOp) : o ≠ .world k := by
  rintro rfl
  simp only [opCode] at ho
  split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done)

/-! ## Each operation -/

theorem world_done {o : Op} {v : Value} {w' : Stilt.World} (h : o.run vs w = .ok (v, w')) :
    Eval.world Copy.memory (o.run vs) (ρ, w) = .done v (ρ, w') := Eval.world_ok h

/-- The length of a list in the register `x`, or a panic when it is no `i64`. -/
theorem len_post {x : Nat} (hr : Rep v (look R x)) (hi : instr? P K.fn pc = some (.len r x))
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (fun v R' => Rep v (look R' r)) (K.at pc R wd)
      (Eval.world Copy.memory ((Op.list .len).run [v]) (ρ, w)) := by
  cases hv : (Op.list .len).run [v] w with
  | error f =>
    rw [show Eval.world Copy.memory ((Op.list .len).run [v]) (ρ, w) = .fault f (ρ, w) from
      Eval.world_error hv]
    cases f with
    | stuck => trivial
    | panic k =>
      rw [Op.run_of_ne (by simp)] at hv
      have h₁ := map_panic_inv hv
      generalize hu : look R x = u at hr
      cases hr with
      | @list xs ws hl _ =>
        have ha := map_panic_inv h₁
        unfold IntTy.check at ha
        split at ha
        · cases ha
        · rename_i hn
          cases ha
          refine ⟨R, wd, .len hi hu fun hlt => hn ?_, e, hw⟩
          have h₁ : IntTy.i64.min = -2 ^ 63 := by decide
          have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
          exact ⟨by rw [h₁]; omega, by rw [h₂]; omega⟩
      | _ => cases h₁
  | ok q =>
    obtain ⟨v', w'⟩ := q
    rw [world_done hv]
    rw [Op.run_of_ne (by simp)] at hv
    obtain ⟨a, h₁, he⟩ := map_ok_inv hv
    cases he
    generalize hu : look R x = u at hr
    cases hr with
    | @list xs ws hl _ =>
      obtain ⟨a, ha, rfl⟩ := map_ok_inv h₁
      obtain ⟨rfl, hn⟩ := check_ok ha
      have hlt : ws.length < 2 ^ 63 := by
        have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
        have := hn.2
        rw [h₂] at this; omega
      refine ⟨_, wd, Star.len hi hu hlt, ?_, e.put hb (Nat.le_refl _) _, .put (Nat.le_refl _) _,
        hw⟩
      simp only [Builds.look_put_same]
      have := Rep.int (.ofNat ws.length)
      rw [show (xs.length : Int) = ws.length by rw [hl]]
      rwa [Int64.toInt_ofNat_of_lt hlt] at this
    | _ => cases h₁

/-- The code of an operation that panics panics alike. -/
theorem op_panics {o : Op} {c : OpCode} {is : List Instr} {k : PanicKind}
    (ho : opCode o = some c) (hi : c.instrs r vs.length = some is) (hc : CodeAt P K.fn pc is)
    (hr : Holds r vs R) (hv : o.run vs w = .error (.panic k)) (hl : c ≠ .len) :
    Panics P (K.at pc R wd) k wd := by
  have pure : (∀ k, o ≠ .world k) → o.apply vs = .error (.panic k) := fun hne => by
    rw [Op.run_of_ne hne] at hv; exact map_panic_inv hv
  cases c with
  | node => cases code_node ho; cases pure (by simp)
  | nums g =>
    simp only [OpCode.instrs, Option.some.injEq] at hi
    subst hi
    obtain ⟨ns, hx, hg⟩ := (nums_rep ho hr).2 k (pure (code_nums ho))
    exact .op hc.head hx hg
  | same =>
    rcases code_same ho with rfl | ⟨j, rfl⟩
    · obtain ⟨ss, rfl, hc⟩ := scalars_panics (pure (by simp))
      have := map_panic_inv hc
      unfold orStuck at this
      split at this <;> cases this
    · obtain ⟨ss, rfl, hc⟩ := scalars_panics (pure (by simp))
      rcases ss with _ | ⟨_ | _ | _ | _, _ | ⟨_, _⟩⟩ <;> simp [Op.compute] at hc
  | print =>
    cases code_print ho
    simp only [Op.run, WorldOp.run] at hv
    split at hv <;> cases hv
  | len => exact absurd rfl hl
  | push =>
    cases code_push ho
    have h := pure (by simp)
    simp only [OpCode.instrs] at hi
    split at hi
    · rename_i h2
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at h2 <;> try omega
      cases v₁ <;> cases h
    · cases hi
  | fail j =>
    cases code_fail ho
    simp only [OpCode.instrs, Option.some.injEq] at hi
    subst hi
    cases pure (by simp)
    exact .op (ns := []) hc.head rfl rfl

/-- **The code of an operation** does what the operation does. -/
theorem op_post {o : Op} {c : OpCode} {is : List Instr} (ho : opCode o = some c)
    (hi : c.instrs r vs.length = some is) (hc : CodeAt P K.fn pc is) (hr : Holds r vs R)
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + is.length) R (fun v R' => Rep v (look R' r)) (K.at pc R wd)
      (Eval.world Copy.memory (o.run vs) (ρ, w)) := by
  cases hv : o.run vs w with
  | error f =>
    rw [show Eval.world Copy.memory (o.run vs) (ρ, w) = .fault f (ρ, w) from Eval.world_error hv]
    cases f with
    | stuck => trivial
    | panic k =>
      by_cases hl : c = .len
      · subst hl
        cases code_len ho
        simp only [OpCode.instrs] at hi
        split at hi
        · rename_i h1
          cases hi
          obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 h1
          have := len_post (l := l) (outs := outs) (hr 0 _ rfl) hc.head e hb hw
          rwa [show Eval.world Copy.memory ((Op.list .len).run [v₁]) (ρ, w) =
            .fault (.panic k) (ρ, w) from Eval.world_error hv] at this
        · cases hi
      · exact ⟨R, wd, op_panics ho hi hc hr hv hl, e, hw⟩
  | ok q =>
    obtain ⟨v, w'⟩ := q
    rw [world_done hv]
    -- An operation that isn't one on the world leaves it as it was.
    have pure : (∀ k, o ≠ .world k) → o.apply vs = .ok v ∧ w' = w := fun hne => by
      rw [Op.run_of_ne hne] at hv
      obtain ⟨a, ha, he⟩ := map_ok_inv hv
      cases he; exact ⟨ha, rfl⟩
    -- The first operand's register, set to what stands for the value.
    have sets : ∀ {u : Val} {fin : Nat}, Rep v u → w'.out = text wd.out →
        Star P (K.at pc R wd) (K.at fin (put R r u) wd) →
        Post P K outs l Γ r fin R (fun v R' => Rep v (look R' r)) (K.at pc R wd)
          (.done v (ρ, w')) := fun hu hw' hs =>
      ⟨_, wd, hs, by simp only [Builds.look_put_same]; exact hu, e.put hb (Nat.le_refl _) _,
        .put (Nat.le_refl _) _, hw'⟩
    have one : ∀ {v₁ : Value}, vs = [v₁] → Rep v₁ (look R r) := fun h => by
      subst h; exact hr 0 _ rfl
    cases c with
    | node =>
      have ht := code_node ho
      subst ht
      obtain ⟨h₁, rfl⟩ := pure (by simp)
      simp only [Op.apply, Except.ok.injEq] at h₁
      subst h₁
      simp only [OpCode.instrs, Option.some.injEq] at hi
      subst hi
      obtain ⟨R', s, hR⟩ := Star.clears (K := K) (wd := wd) vs.length (r + 1)
        (R := put R r (.node ((List.range' r vs.length).map (look R)))) hc.tail
      have hsame : ∀ y < r, look R' y = look R y := fun y hy =>
        (hR y (by omega)).trans (Builds.look_put_ne _ _ (Nat.ne_of_lt hy))
      refine ⟨R', wd, (Star.node hc.head).trans ?_, ?_, e.same fun q hq _ => hsame _ (hb.lt q hq),
        fun y hy _ => hsame y hy, hw⟩
      · have : pc + (Instr.node r (List.range' r vs.length) :: clears r vs.length).length =
            pc + 1 + vs.length := by simp [clears]; omega
        rw [this]; exact s
      · simp only [hR r (Nat.lt_succ_self _), Builds.look_put_same]
        exact .tuple (by simp) hr.items
    | nums g =>
      obtain ⟨h₁, rfl⟩ := pure (code_nums ho)
      simp only [OpCode.instrs, Option.some.injEq] at hi
      subst hi
      obtain ⟨ns, n, hx, hg, hu⟩ := (nums_rep ho hr).1 v h₁
      exact sets hu hw (Star.op hc.head hx hg)
    | same =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 h1
        have hr₁ := one rfl
        have hv₁ : w' = w ∧ Rep v (look R r) := by
          rcases code_same ho with rfl | ⟨k, rfl⟩
          · obtain ⟨h₁, rfl⟩ := pure (by simp)
            obtain ⟨ss, s, hs, hc, rfl⟩ := scalars_inv h₁
            rcases ss with _ | ⟨a, _ | ⟨_, _⟩⟩ <;>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq,
                and_false] at hs
            subst hs
            obtain ⟨ts, hts, rfl⟩ := map_ok_inv hc
            cases a <;> simp [orStuck, Scalar.str?] at hts
            subst hts
            exact ⟨rfl, by simpa [Scalar.value, String.join] using hr₁⟩
          · obtain ⟨h₁, rfl⟩ := pure (by simp)
            obtain ⟨ss, s, hs, hc, rfl⟩ := scalars_inv h₁
            rcases ss with _ | ⟨a | _ | _ | _, _ | ⟨_, _⟩⟩ <;>
              simp only [Op.compute, reduceCtorEq] at hc
            cases hc
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
            subst hs
            obtain ⟨n, hn, rfl⟩ := hr₁.int_inv
            exact ⟨rfl, hn ▸ .shown n⟩
        obtain ⟨rfl, hv₁⟩ := hv₁
        exact ⟨R, wd, .refl _, hv₁, e, .refl, hw⟩
      · cases hi
    | print =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 h1
        have hr₁ := one rfl
        have ht := code_print ho
        subst ht
        generalize hu : look R r = u at hr₁
        cases hr₁ with
        | shown n =>
          cases hv
          refine ⟨_, _, (Star.print hc.head hu).trans (Star.num hc.tail.head), ?_,
            e.put hb (Nat.le_refl _) _, .put (Nat.le_refl _) _, ?_⟩
          · simp only [Builds.look_put_same]; exact .unit
          · simp only [text_append, ← hw, ite_true]
        | _ => cases hv
      · cases hi
    | len =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 h1
        have ht := code_len ho
        subst ht
        rw [← world_done hv]
        exact len_post (one rfl) hc.head e hb hw
      · cases hi
    | push =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        have ht := code_push ho
        subst ht
        obtain ⟨h₁, rfl⟩ := pure (by simp)
        rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at h1 <;> try omega
        have hr₁ : Rep v₁ (look R r) := hr 0 _ rfl
        have hr₂ : Rep v₂ (look R (r + 1)) := hr 1 _ rfl
        generalize hu : look R r = u at hr₁
        cases hr₁ with
        | @list vs ws hl hs =>
          cases h₁
          refine ⟨_, wd, (Star.push hc.head hu).trans (Star.num hc.tail.head), ?_,
            (e.put hb (Nat.le_refl _) _).put hb (Nat.le_succ _) _,
            (Keeps.put (Nat.le_refl _) _).trans (.put (Nat.le_succ _) _) (Nat.le_refl _), hw⟩
          show Rep (.list (vs ++ [v₂])) (look (put (put R r _) (r + 1) (.num 0)) r)
          rw [Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self r)), Builds.look_put_same]
          refine .list (by simp [hl]) fun i v w hv hw => ?_
          by_cases h : i < vs.length
          · rw [List.getElem?_append_left h] at hv
            rw [List.getElem?_append_left (hl ▸ h)] at hw
            exact hs i v w hv hw
          · rw [List.getElem?_append_right (by omega)] at hv
            rw [List.getElem?_append_right (by omega), ← hl] at hw
            cases hk : i - vs.length with
            | zero => rw [hk] at hv hw; cases hv; cases hw; exact hr₂
            | succ k => rw [hk] at hv; cases hv
        | _ => cases h₁
      · cases hi
    | fail k =>
      cases code_fail ho
      cases (pure (by simp)).1

end Translate

end Counts

end Stilt
