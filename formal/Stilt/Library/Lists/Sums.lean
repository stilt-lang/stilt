import Stilt.Library.Lists.Values

/-!
# Sums

`T.sum(xs)`, which `std/prelude.lt` writes as `xs.fold(0, |total, x| total + x)` for every
numeric type (std.clamp-and-sum). On an integer type each addition is checked, so whether it
panics depends on the sums on the way, and not only on the whole one.
-/

namespace Stilt.Library.Lists

/-- `T.sum(xs)` on an integer type. -/
def sum (k : IntTy) (xs : List Int) : Except Panic Int :=
  fold xs 0 fun total x => k.checked (total + x)

/-- The sums on the way from `init` on are all in the type's range. -/
def SumsFit (k : IntTy) (init : Int) (xs : List Int) : Prop :=
  ∀ n, 0 < n → n ≤ xs.length → k.Contains (init + (xs.take n).sum)

theorem sumsFit_cons {k : IntTy} {init x : Int} {xs : List Int} :
    SumsFit k init (x :: xs) ↔ k.Contains (init + x) ∧ SumsFit k (init + x) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 1 (by omega) (by rw [List.length_cons]; omega), fun n hn hn' => ?_⟩
    have := h (n + 1) (by omega) (by rw [List.length_cons]; omega)
    rwa [List.take_succ_cons, List.sum_cons, ← Int.add_assoc] at this
  · rintro ⟨h, hs⟩ n hn hn'
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.take_succ_cons, List.sum_cons, ← Int.add_assoc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h
    · exact hs n hn (by rw [List.length_cons] at hn'; omega)

theorem sum_from (k : IntTy) (xs : List Int) (init : Int) :
    (SumsFit k init xs →
      xs.foldlM (fun total x => k.checked (total + x)) init = .ok (init + xs.sum)) ∧
    (¬ SumsFit k init xs →
      xs.foldlM (fun total x => k.checked (total + x)) init = .error ⟨.overflow, none⟩) := by
  induction xs generalizing init with
  | nil =>
    refine ⟨fun _ => ?_, fun h => absurd (fun n h h' => ?_) h⟩
    · rw [List.sum_nil, Int.add_zero]; rfl
    · rw [List.length_nil] at h'; omega
  | cons x xs ih =>
    rw [List.foldlM_cons, sumsFit_cons, List.sum_cons, ← Int.add_assoc]
    by_cases h : k.Contains (init + x)
    · rw [IntTy.checked_ok h]
      exact ⟨fun hs => (ih _).1 hs.2, fun hs => (ih _).2 fun hs' => hs ⟨h, hs'⟩⟩
    · rw [IntTy.checked_error h]
      exact ⟨fun hs => absurd hs.1 h, fun _ => rfl⟩

/-- `sum` adds the elements from the first to the last onto a zero, and panics with `overflow`
exactly when the sum of some of them from the first on isn't in the type's range
(std.clamp-and-sum). -/
theorem sum_spec (k : IntTy) (xs : List Int) :
    (SumsFit k 0 xs → sum k xs = .ok xs.sum) ∧
      (¬ SumsFit k 0 xs → sum k xs = .error ⟨.overflow, none⟩) := by
  have := sum_from k xs 0
  unfold sum
  rw [fold_calls]
  rwa [Int.zero_add] at this

/-- On floats, whose additions never panic, the sum is `0.0 + x₀ + x₁ + …`, from the left. -/
theorem sum_floats {F : Type} [Add F] (zero : F) (xs : List F) :
    fold (m := Except Panic) xs zero (fun total x => pure (total + x)) =
      .ok (xs.foldl (· + ·) zero) := fold_pure _ _ _

/-! ## Examples

The sum of 100, 100 and -100 overflows an `i8`, though it is 100. The zero is `0.0`, so the sum
of `-0.0` alone is `0.0`. -/

#guard sum .i8 [100, 27, -100] = .ok 27
#guard sum .i8 [100, 100, -100] = .error ⟨.overflow, none⟩
#guard sum .i8 [] = .ok 0
#guard (([-0.0].foldl (· + ·) 0.0 : Float).toBits == (0.0 : Float).toBits) &&
  (-0.0 : Float).toBits != (0.0 : Float).toBits

end Stilt.Library.Lists
