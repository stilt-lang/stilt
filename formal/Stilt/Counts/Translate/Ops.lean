import Stilt.Counts.Translate.Star

/-!
# Operations

`op_post`: the code of an operation leaves in its first operand's register what the calculus's
operation gives, and prints what it prints.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {K : Site} {outs : List Nat} {l : Option (Nat × Nat)} {Γ : Slots}
  {r n pc : Nat} {R : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {vs : List Value} {v : Value} {u : Val}

/-! ## What stands for a value of each form -/

theorem Rep.int_inv {a : Int} (h : Rep (.int a) u) : ∃ n, u = .num n ∧ a = n.toInt := by
  cases h; exact ⟨_, rfl, rfl⟩

theorem Rep.bool_inv {b : Bool} (h : Rep (.bool b) u) : u = .num (if b then 1 else 0) := by
  cases h; rfl

theorem Rep.str_inv {s : String} (h : Rep (.str s) u) : ∃ n, u = .num n ∧ s = toString n.toInt := by
  cases h; exact ⟨_, rfl, rfl⟩

theorem Rep.list_inv (h : Rep (.list vs) u) : ∃ ws, u = .node ws ∧ vs.length = ws.length ∧
    ∀ (i : Nat) v w, vs[i]? = some v → ws[i]? = some w → Rep v w := by
  cases h with | list hl h => exact ⟨_, rfl, hl, h⟩

/-- The values of a list are in the registers from `r` on. -/
def Holds (r : Nat) (vs : List Value) (R : List Val) : Prop :=
  ∀ (i : Nat) v, vs[i]? = some v → Rep v (look R (r + i))

theorem Holds.items (h : Holds r vs R) (i : Nat) (v : Value) (u : Val) (hv : vs[i]? = some v)
    (hu : ((List.range' r vs.length).map (look R))[i]? = some u) : Rep v u := by
  have hi : i < vs.length := (List.getElem?_eq_some_iff.1 hv).1
  rw [List.getElem?_map, List.getElem?_range' hi] at hu
  simp only [Nat.one_mul, Option.map_some, Option.some.injEq] at hu
  exact hu ▸ h i v hv

/-! ## Numbers -/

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

theorem map_ok_inv {A B E : Type} {f : A → B} {x : Except E A} {b : B} (h : f <$> x = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem scalars_inv {o : Op} (h : o.applyScalars vs = .ok v) :
    ∃ ss s, vs = ss.map Scalar.value ∧ o.compute ss = .ok s ∧ v = s.value := by
  unfold Op.applyScalars at h
  split at h
  · rename_i ss hs
    obtain ⟨s, h₁, h₂⟩ := map_ok_inv h
    refine ⟨ss, s, ?_, h₁, h₂.symm⟩
    clear h h₁
    induction vs generalizing ss with
    | nil => simp at hs; subst hs; rfl
    | cons u us ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨a, ha, as, has, he⟩ := hs
      cases he
      rw [List.map_cons, ← ih as has]
      cases u <;> cases ha <;> rfl
  · cases h

/-- What a code of numbers gives stands for what the operation gives. -/
theorem nums_rep {o : Op} {g : List Int64 → Int64} (ho : opCode o = some (.nums g))
    (hv : o.apply vs = .ok v) (hr : Holds r vs R) :
    ∃ ns : List Int64, (List.range' r vs.length).map (look R) = ns.map .num ∧
      Rep v (.num (g ns)) := by
  have two : ∀ {a b : Int}, Holds r [.int a, .int b] R → ∃ n m : Int64, a = n.toInt ∧ b = m.toInt ∧
      (List.range' r 2).map (look R) = [.num n, .num m] := by
    intro a b hr
    obtain ⟨n, hn, ha⟩ := (hr 0 _ rfl).int_inv
    obtain ⟨m, hm, hb⟩ := (hr 1 _ rfl).int_inv
    exact ⟨n, m, ha, hb, by
      simp only [List.range', List.map_cons, List.map_nil]; rw [← hn, ← hm]; rfl⟩
  cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
  case arith a k =>
    cases k <;> simp only [Option.some.injEq, reduceCtorEq, OpCode.nums.injEq] at ho
    subst ho
    obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
    rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [Op.compute, reduceCtorEq] at hc
    obtain ⟨c, hc', rfl⟩ := map_ok_inv hc
    obtain ⟨n, m, rfl, rfl, hx⟩ := two hr
    refine ⟨[n, m], hx, ?_⟩
    simp only [hc']
    have := Rep.int (.ofInt c)
    rwa [ofInt_toInt (arith_contains hc')] at this
  case compare c k =>
    simp only [OpCode.nums.injEq] at ho
    subst ho
    obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
    rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [Op.compute, reduceCtorEq] at hc
    cases hc
    obtain ⟨n, m, rfl, rfl, hx⟩ := two hr
    exact ⟨[n, m], hx, Rep.bool _⟩
  case not =>
    simp only [OpCode.nums.injEq] at ho
    subst ho
    obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
    rcases ss with _ | ⟨_ | _ | b | _, _ | ⟨_, _⟩⟩ <;> simp only [Op.compute, reduceCtorEq] at hc
    cases hc
    refine ⟨[if b then 1 else 0], ?_, ?_⟩
    · have := (hr 0 _ rfl).bool_inv
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.range']
      rw [← this]; rfl
    · cases b
      · exact Rep.bool true
      · exact Rep.bool false
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
    | (cases ho; done)

/-! ## Each operation -/

theorem world_done {o : Op} {v : Value} {w' : Stilt.World} (h : o.run vs w = .ok (v, w')) :
    Eval.world Copy.memory (o.run vs) (ρ, w) = .done v (ρ, w') := Eval.world_ok h

/-- The length of a list in the register `x`. -/
theorem len_post {x : Nat} (hr : Rep v (look R x)) (hi : instr? P K.fn pc = some (.len r x))
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (fun v R' => Rep v (look R' r)) (K.at pc R wd)
      (Eval.world Copy.memory ((Op.list .len).run [v]) (ρ, w)) := by
  cases hv : (Op.list .len).run [v] w with
  | error f =>
    rw [show Eval.world Copy.memory ((Op.list .len).run [v]) (ρ, w) = .fault f (ρ, w) from
      Eval.world_error hv]
    cases f <;> trivial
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
      refine ⟨_, wd, Star.len hi hu, ?_, e.put hb (Nat.le_refl _) _, .put (Nat.le_refl _) _, hw⟩
      simp only [Builds.look_put_same]
      have := Rep.int (.ofNat ws.length)
      rw [show (xs.length : Int) = ws.length by rw [hl]]
      rwa [Int64.toInt_ofNat_of_lt] at this
      have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
      have := hn.2
      rw [h₂] at this; omega
    | _ => cases h₁

/-- **The code of an operation** does what the operation does. -/
theorem op_post {o : Op} {c : OpCode} {is : List Instr} (ho : opCode o = some c)
    (hi : c.instrs r vs.length = some is) (hc : CodeAt P K.fn pc is) (hr : Holds r vs R)
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + is.length) R (fun v R' => Rep v (look R' r)) (K.at pc R wd)
      (Eval.world Copy.memory (o.run vs) (ρ, w)) := by
  cases hv : o.run vs w with
  | error f =>
    rw [show Eval.world Copy.memory (o.run vs) (ρ, w) = .fault f (ρ, w) from Eval.world_error hv]
    cases f <;> trivial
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
      have ht : o = .tuple := by
        cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
        case tuple => rfl
        all_goals first
          | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
          | (cases ho; done)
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
      have hne : ∀ k, o ≠ .world k := by
        rintro k rfl
        simp only [opCode] at ho
        split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done)
      obtain ⟨h₁, rfl⟩ := pure hne
      simp only [OpCode.instrs, Option.some.injEq] at hi
      subst hi
      obtain ⟨ns, hx, hu⟩ := nums_rep ho h₁ hr
      exact sets hu hw (Star.op hc.head hx)
    | same =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 h1
        have hr₁ := one rfl
        have hv₁ : w' = w ∧ Rep v (look R r) := by
          cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
          case showInt k =>
            obtain ⟨h₁, rfl⟩ := pure (by simp)
            obtain ⟨ss, s, hs, hc, rfl⟩ := scalars_inv h₁
            rcases ss with _ | ⟨a | _ | _ | _, _ | ⟨_, _⟩⟩ <;>
              simp only [Op.compute, reduceCtorEq] at hc
            cases hc
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
            subst hs
            obtain ⟨n, hn, rfl⟩ := hr₁.int_inv
            exact ⟨rfl, hn ▸ .shown n⟩
          case concat =>
            obtain ⟨h₁, rfl⟩ := pure (by simp)
            obtain ⟨ss, s, hs, hc, rfl⟩ := scalars_inv h₁
            rcases ss with _ | ⟨a, _ | ⟨_, _⟩⟩ <;>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq,
                and_false] at hs
            subst hs
            obtain ⟨ts, hts, rfl⟩ := map_ok_inv hc
            cases a <;> simp [orStuck, Scalar.str?] at hts
            subst hts
            exact ⟨rfl, by simpa [Scalar.value, String.join] using hr₁⟩
          all_goals first
            | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
            | (cases ho; done)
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
        have ht : o = .world (.write false true) := by
          cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
          all_goals first
            | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done) | skip)
            | (cases ho; done)
          rename_i he; exact he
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
        have ht : o = .list .len := by
          cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
          all_goals first
            | (split at ho <;> first | (rename_i he; exact he) | (cases ho; done))
            | (cases ho; done)
        subst ht
        rw [← world_done hv]
        exact len_post (one rfl) hc.head e hb hw
      · cases hi
    | push =>
      simp only [OpCode.instrs] at hi
      split at hi
      · rename_i h1
        cases hi
        have ht : o = .list .push := by
          cases o <;> simp only [opCode, Option.some.injEq, reduceCtorEq] at ho
          all_goals first
            | (split at ho <;> first | (rename_i he; exact he) | (cases ho; done))
            | (cases ho; done)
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

end Translate

end Counts

end Stilt
