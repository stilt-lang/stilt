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

/-- An operation on scalars that panics does so on their values. -/
theorem scalars_panics {o : Op} {k : PanicKind} (h : o.applyScalars vs = .error (.panic k)) :
    ∃ ss, vs = ss.map Scalar.value ∧ o.compute ss = .error (.panic k) := by
  unfold Op.applyScalars at h
  split at h
  · rename_i ss hs
    refine ⟨ss, ?_, ?_⟩
    · clear h
      induction vs generalizing ss with
      | nil => simp at hs; subst hs; rfl
      | cons u us ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨a, ha, as, has, he⟩ := hs
        cases he
        rw [List.map_cons, ← ih as has]
        cases u <;> cases ha <;> rfl
    · cases hc : o.compute ss with
      | ok s => rw [hc] at h; cases h
      | error f => rw [hc] at h; cases h; rfl
  · cases h

/-- What a code of numbers gives stands for what the operation gives, and it panics when the
operation does. -/
theorem nums_rep {o : Op} {g : List Int64 → Except PanicKind Int64}
    (ho : opCode o = some (.nums g)) (hr : Holds r vs R) :
    (∀ v, o.apply vs = .ok v → ∃ ns n, (List.range' r vs.length).map (look R) = ns.map .num ∧
      g ns = .ok n ∧ Rep v (.num n)) ∧
    ∀ k, o.apply vs = .error (.panic k) →
      ∃ ns, (List.range' r vs.length).map (look R) = ns.map .num ∧ g ns = .error k := by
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
    refine ⟨fun v hv => ?_, fun k hv => ?_⟩
    · obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
      rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [Op.compute, reduceCtorEq] at hc
      obtain ⟨c, hc', rfl⟩ := map_ok_inv hc
      obtain ⟨n, m, rfl, rfl, hx⟩ := two hr
      refine ⟨[n, m], .ofInt c, hx, by simp only [hc'], ?_⟩
      have := Rep.int (.ofInt c)
      rwa [ofInt_toInt (arith_contains hc')] at this
    · obtain ⟨ss, rfl, hc⟩ := scalars_panics hv
      rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [Op.compute, reduceCtorEq, Except.error.injEq] at hc
      obtain ⟨n, m, rfl, rfl, hx⟩ := two hr
      refine ⟨[n, m], hx, ?_⟩
      cases ha : IntTy.i64.arith a n.toInt m.toInt with
      | ok c => rw [ha] at hc; cases hc
      | error f => rw [ha] at hc; cases hc; simp only [ha]
  case compare c k =>
    simp only [OpCode.nums.injEq] at ho
    subst ho
    refine ⟨fun v hv => ?_, fun k hv => ?_⟩
    · obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
      rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [Op.compute, reduceCtorEq] at hc
      cases hc
      obtain ⟨n, m, rfl, rfl, hx⟩ := two hr
      exact ⟨[n, m], _, hx, rfl, Rep.bool _⟩
    · obtain ⟨ss, rfl, hc⟩ := scalars_panics hv
      rcases ss with _ | ⟨a₁ | _ | _ | _, _ | ⟨a₂ | _ | _ | _, _ | ⟨_, _⟩⟩⟩ <;>
        simp [Op.compute] at hc
  case not =>
    simp only [OpCode.nums.injEq] at ho
    subst ho
    refine ⟨fun v hv => ?_, fun k hv => ?_⟩
    · obtain ⟨ss, s, rfl, hc, rfl⟩ := scalars_inv hv
      rcases ss with _ | ⟨_ | _ | b | _, _ | ⟨_, _⟩⟩ <;> simp only [Op.compute, reduceCtorEq] at hc
      cases hc
      refine ⟨[if b then 1 else 0], _, ?_, rfl, ?_⟩
      · have := (hr 0 _ rfl).bool_inv
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.range']
        rw [← this]; rfl
      · cases b
        · exact Rep.bool true
        · exact Rep.bool false
    · obtain ⟨ss, rfl, hc⟩ := scalars_panics hv
      rcases ss with _ | ⟨_ | _ | b | _, _ | ⟨_, _⟩⟩ <;> simp [Op.compute] at hc
  all_goals first
    | (split at ho <;> first | (rename_i he; cases he; done) | (cases ho; done))
    | (cases ho; done)

end Translate

end Counts

end Stilt
