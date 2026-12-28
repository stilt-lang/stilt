import Stilt.Library.Regex.Code

/-!
# The size of a pattern bounds its instructions

`count_le`, for each pattern that `compile` takes (std.regex-syntax).
-/

namespace Stilt.Library.Regex

/-! ## The size bounds the number of instructions -/

mutual

/-- Whether every quantifier has bounds of at most 1,000, in order, as `count` of the parser
requires. -/
def inBounds : Node → Bool
  | .empty | .chars _ | .test _ => true
  | .seq items => allInBounds items
  | .either options => allInBounds options
  | .group _ inner => inBounds inner
  | .rep inner min none _ => inBounds inner && decide (min ≤ 1000)
  | .rep inner min (some max) _ => inBounds inner && decide (min ≤ max) && decide (max ≤ 1000)

def allInBounds : List Node → Bool
  | [] => true
  | n :: ns => inBounds n && allInBounds ns

end

theorem rep_size {s k : Nat} (hs : (Nat.min s 100000 + 1) * Nat.min k 1001 + 1 ≤ 100000)
    (hk : 0 < k) (hk' : k ≤ 1001) :
    s ≤ 100000 ∧ (Nat.min s 100000 + 1) * Nat.min k 1001 = (s + 1) * k := by
  have h0 : Nat.min k 1001 = k := Nat.min_eq_left hk'
  rw [h0] at hs ⊢
  have h1 : Nat.min s 100000 + 1 ≤ (Nat.min s 100000 + 1) * k := Nat.le_mul_of_pos_right _ hk
  have h2 : s < 100000 := by
    rcases Nat.lt_or_ge s 100000 with h | h
    · exact h
    · have : Nat.min s 100000 = 100000 := Nat.min_eq_right h
      omega
  rw [show Nat.min s 100000 = s from Nat.min_eq_left (Nat.le_of_lt h2)]
  exact ⟨Nat.le_of_lt h2, rfl⟩

theorem required_le {len w : Nat} (hw : w ≤ len + 2) (n : Nat) : required len w n ≤ n * (len + 3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Nat.zero_le _
    | 1 => simp only [required]; omega
    | n + 2 =>
      have := ih (n + 1) (by omega)
      rw [required, Nat.succ_mul]; omega

/-- A quantifier has at most three times as many instructions as its size. -/
theorem countRep_le (ends : Bool) {len s min : Nat} {max : Option Nat} (hl : len ≤ 3 * s)
    (hm : ∀ m, max = some m → min ≤ m) :
    countRep ends len min max ≤ 3 * ((s + 1) * max.getD (min + 1) + 1) := by
  have hw : width ends len ≤ len + 2 := by unfold width; split <;> omega
  have h1 := required_le hw min
  have h2 : ∀ n, n * (len + 3) ≤ 3 * ((s + 1) * n) := fun n => by
    have := Nat.mul_le_mul_left n (show len + 3 ≤ 3 * (s + 1) by omega)
    rwa [Nat.mul_left_comm, Nat.mul_comm n (s + 1)] at this
  unfold countRep
  cases max with
  | none =>
    have := h2 (min + 1)
    rw [Nat.succ_mul] at this
    simp only [Option.getD_none]; omega
  | some m =>
    have h3 := Nat.mul_le_mul_left (m - min) (show width ends len + 1 ≤ len + 3 by omega)
    have h4 : min * (len + 3) + (m - min) * (len + 3) = m * (len + 3) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (hm m rfl)]
    have := h2 m
    simp only [Option.getD_some]; omega

mutual

/-- A pattern whose size is at most 100,000 has at most three times as many instructions as its
size. So the program that `compile` gives has at most 300,003 (std.regex-syntax). -/
theorem count_le : ∀ (n : Node), inBounds n = true → size n ≤ 100000 → count n ≤ 3 * size n
  | .empty, _, _ | .chars _, _, _ | .test _, _, _ => by simp [count, size]
  | .seq items, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]; exact counts_le items h hs
  | .either options, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]
    have := countEither_le options h (by omega); omega
  | .group _ inner, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]
    have := count_le inner h (by omega); omega
  | .rep inner min none _, h, hs => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [size, Option.getD_none] at hs ⊢
    obtain ⟨h1, h2⟩ := rep_size hs (Nat.succ_pos _) (by omega)
    rw [h2, count]
    exact countRep_le _ (count_le inner h.1 h1) (fun _ h => by cases h)
  | .rep inner min (some max) _, h, hs => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [size, Option.getD_some] at hs ⊢
    rw [count]
    rcases Nat.eq_zero_or_pos max with rfl | hm
    · have : min = 0 := by omega
      subst this; simp [countRep, required]
    obtain ⟨h1, h2⟩ := rep_size hs hm (by omega)
    rw [h2]
    exact countRep_le _ (count_le inner h.1.1 h1) (fun _ h' => by cases h'; exact h.1.2)

theorem counts_le : ∀ (ns : List Node), allInBounds ns = true → sizes ns ≤ 100000 →
    counts ns ≤ 3 * sizes ns
  | [], _, _ => Nat.zero_le _
  | n :: ns, h, hs => by
    simp only [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [counts]
    have h1 := count_le n h.1 (by omega)
    have h2 := counts_le ns h.2 (by omega)
    omega

theorem countEither_le : ∀ (ns : List Node), allInBounds ns = true → sizes ns ≤ 100000 →
    countEither ns ≤ 2 * ns.length + 3 * sizes ns
  | [], _, _ => Nat.zero_le _
  | [n], h, hs => by
    simp only [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [countEither]
    have := count_le n h.1 (by omega); omega
  | n :: o :: ns, h, hs => by
    rw [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [countEither, List.length_cons]
    have h1 := count_le n h.1 (by omega)
    have h2 := countEither_le (o :: ns) h.2 (by omega)
    omega

end

end Stilt.Library.Regex
