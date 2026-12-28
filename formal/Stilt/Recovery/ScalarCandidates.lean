import Stilt.Recovery.Shrink
import Stilt.Numbers

/-!
# The candidates of a scalar

What tests.shrink-candidates lists for integers, floats and strings, in order. Each candidate
is less than its value by a measure (`intSize`, `floatSize`, `charsSize`), so no chain of them
goes on for ever, and a value without candidates is `0`, `0.0` or `""`.

A finite float is a whole number over a power of two here, with its sign, so that `-0.0` and
`0.0` are two values as their bits are; `trunc` and the half of a whole number are exact on
floats, so the model computes what the floats would. Its values have no bound, which the
candidates never reach: they have a smaller magnitude than the value.
-/

namespace Stilt.Recovery

/-- Leaves out the candidates identical to the value or to an earlier one. -/
def leaveOut {α : Type} [DecidableEq α] (v : α) (l : List α) : List α :=
  (l.filter (· ≠ v)).eraseDups

theorem mem_leaveOut {α : Type} [DecidableEq α] {v c : α} {l : List α} :
    c ∈ leaveOut v l ↔ c ∈ l ∧ c ≠ v := by simp [leaveOut]

/-! ## Integers -/

/-- The candidates of an integer. -/
def intCands (k : IntTy) (x : Int) : List Int :=
  if x = 0 then []
  else leaveOut x ([0] ++ (if x < 0 ∧ k.Contains (-x) then [-x] else []) ++ [x.tdiv 2] ++
    [if 0 < x then x - 1 else x + 1])

/-- The size of an integer: a negative one is just above its opposite. -/
def intSize (x : Int) : Nat := 2 * x.natAbs + if x < 0 then 1 else 0

/-- **A candidate of an integer is of its type and smaller** (tests.shrink-candidates). -/
theorem intCands_spec {k : IntTy} {x c : Int} (hx : k.Contains x) (h : c ∈ intCands k x) :
    k.Contains c ∧ intSize c < intSize x := by
  unfold intCands at h
  split at h
  · simp at h
  rename_i h0
  rw [mem_leaveOut] at h
  obtain ⟨h, hne⟩ := h
  have hk : k.min ≤ 0 ∧ 0 ≤ k.max := by cases k <;> decide
  have h2 : x.tdiv 2 = if 0 ≤ x then x / 2 else -(-x / 2) := by
    split
    · exact Int.tdiv_eq_ediv_of_nonneg (by assumption)
    · rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  unfold IntTy.Contains at hx ⊢
  simp only [List.mem_append, List.mem_singleton] at h
  unfold intSize
  rcases h with ((rfl | h) | rfl) | rfl
  · refine ⟨hk, ?_⟩; split <;> split <;> omega
  · split at h
    · rename_i hn
      rw [List.mem_singleton.1 h]
      refine ⟨hn.2, ?_⟩; split <;> split <;> omega
    · cases h
  · rw [h2] at hne ⊢; refine ⟨?_, ?_⟩ <;> split <;> (try split) <;> (try split) <;> omega
  · refine ⟨?_, ?_⟩ <;> split <;> (try split) <;> (try split) <;> omega

theorem intCands_nil {k : IntTy} {x : Int} : intCands k x = [] ↔ x = 0 := by
  constructor
  · intro h
    by_cases h0 : x = 0
    · exact h0
    · have : (0 : Int) ∈ intCands k x := by
        rw [intCands, ite_eq_right h0, mem_leaveOut]; exact ⟨by simp, fun h => h0 h.symm⟩
      rw [h] at this; cases this
  · rintro rfl; rfl

/-- The least `i8` has no opposite, so it isn't a candidate. -/
example : intCands .i8 (-128) = [0, -64, -127] ∧ intCands .i8 (-5) = [0, 5, -2, -4] ∧
    intCands .i8 1 = [0] := by decide

/-! ## Strings -/

/-- The candidates of a string, by its scalar values: `""`, the string without its first half,
that half, the string without each one, and with each one replaced by `a`. -/
def charCands (cs : List Char) : List (List Char) :=
  leaveOut cs ([[]] ++ [cs.drop (cs.length / 2), cs.take (cs.length / 2)] ++
    (List.range cs.length).map cs.eraseIdx ++ (List.range cs.length).map (cs.set · 'a'))

/-- The size of a string: its length, then how many of its characters aren't `a`. -/
def charsSize (cs : List Char) : Nat := 2 * cs.length + cs.countP (· ≠ 'a')

theorem countP_set_le (cs : List Char) : ∀ i, i < cs.length → cs.set i 'a' ≠ cs →
    (cs.set i 'a').countP (· ≠ 'a') < cs.countP (· ≠ 'a') := by
  induction cs with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
    intro i hi hne
    cases i with
    | zero =>
      have hc : c ≠ 'a' := by rintro rfl; exact hne rfl
      simp [List.set, hc]
    | succ i =>
      have := ih i (by simpa using hi) (by intro h; exact hne (by simp [List.set, h]))
      simp only [List.set, List.countP_cons] at this ⊢
      omega

/-- **A candidate of a string is smaller** (tests.shrink-candidates). -/
theorem charCands_smaller {cs ds : List Char} (h : ds ∈ charCands cs) :
    charsSize ds < charsSize cs := by
  rw [charCands, mem_leaveOut] at h
  obtain ⟨h, hne⟩ := h
  -- A shorter part of the string has no more characters other than `a`.
  have short : ds.Sublist cs → charsSize ds < charsSize cs := by
    intro hs
    have h1 := hs.length_le
    have h2 := hs.countP_le (p := fun c => decide (c ≠ 'a'))
    have h3 : ds.length ≠ cs.length := fun h => hne (hs.eq_of_length h)
    unfold charsSize; omega
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at h
  rcases h with ((rfl | rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, hi, rfl⟩
  · exact short (List.nil_sublist _)
  · exact short (List.drop_sublist _ _)
  · exact short (List.take_sublist _ _)
  · exact short (List.eraseIdx_sublist _ _)
  · have := countP_set_le cs i hi hne
    unfold charsSize
    rw [List.length_set]; omega

theorem charCands_nil {cs : List Char} : charCands cs = [] ↔ cs = [] := by
  constructor
  · intro h
    by_cases h0 : cs = []
    · exact h0
    · have : [] ∈ charCands cs := by
        rw [charCands, mem_leaveOut]; exact ⟨by simp, fun h => h0 h.symm⟩
      rw [h] at this; cases this
  · rintro rfl; rfl

example : charCands ['x', 'a'] = [[], ['a'], ['x'], ['a', 'a']] := by decide

/-! ## Floats -/

/-- A float: not a number, an infinity, or `n / 2^k` with a sign, in lowest terms. -/
inductive Flt where
  | nan
  | infinite (neg : Bool)
  | finite (neg : Bool) (n k : Nat)
  deriving DecidableEq, Repr

namespace Flt

/-- `0.0`. -/
def zero : Flt := .finite false 0 0

/-- Lowest terms: `n` is odd unless `k` is 0. -/
def Lowest : Flt → Prop
  | .finite _ n k => k = 0 ∨ n % 2 = 1
  | _ => True

/-- The candidates of a float. The value is negative when it is less than 0, which `-0.0` isn't,
and whole when `k` is 0. -/
def cands : Flt → List Flt
  | .nan => [zero]
  | .infinite _ => [zero]
  | .finite neg n k =>
    leaveOut (.finite neg n k) ([zero] ++ (if neg ∧ n ≠ 0 then [.finite false n k] else []) ++
      [.finite neg (n / 2 ^ k) 0] ++ (if k = 0 then [.finite neg (n / 2) 0] else []))

/-- The size of a float: its whole part, then whether it has a fraction, then its sign. -/
def floatSize : Flt → Nat
  | .nan => 1
  | .infinite _ => 1
  | .finite neg n k => 4 * (n / 2 ^ k) + (if k = 0 then 0 else 2) + if neg then 1 else 0

/-- **A candidate of a float is smaller, and in lowest terms as it is** (tests.shrink-candidates):
truncating and halving end at `0.0`.

 -/
theorem cands_smaller {x c : Flt} (hx : x.Lowest) (h : c ∈ x.cands) :
    floatSize c < floatSize x ∧ c.Lowest := by
  cases x with
  | nan => simp only [cands, List.mem_singleton] at h; subst h; exact ⟨by decide, .inl rfl⟩
  | infinite neg =>
    simp only [cands, List.mem_singleton] at h; subst h; exact ⟨Nat.zero_lt_one, .inl rfl⟩
  | finite neg n k =>
    rw [cands, mem_leaveOut] at h
    obtain ⟨h, hne⟩ := h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with ((rfl | h) | rfl) | h
    · refine ⟨?_, .inl rfl⟩
      simp only [floatSize, zero]
      by_cases hk : k = 0
      · subst hk
        cases neg with
        | true => simp
        | false =>
          have : n ≠ 0 := by rintro rfl; exact hne rfl
          simp; omega
      · simp [hk]; omega
    · split at h
      · rename_i hn
        rw [List.mem_singleton.1 h]
        exact ⟨by simp [floatSize, hn.1], hx⟩
      · cases h
    · refine ⟨?_, .inl rfl⟩
      simp only [floatSize, Nat.pow_zero, Nat.div_one, ite_true]
      by_cases hk : k = 0
      · subst hk; simp at hne
      · simp [hk]
    · split at h
      · rename_i hk
        rw [List.mem_singleton.1 h] at hne ⊢
        subst hk
        refine ⟨?_, .inl rfl⟩
        have : n ≠ 0 := by rintro rfl; exact hne rfl
        simp only [floatSize, Nat.pow_zero, Nat.div_one]; omega
      · cases h

theorem cands_nil {x : Flt} : x.cands = [] ↔ x = zero := by
  constructor
  · intro h
    cases x with
    | nan => simp [cands] at h
    | infinite neg => simp [cands] at h
    | finite neg n k =>
      by_cases h0 : Flt.finite neg n k = zero
      · exact h0
      · have : zero ∈ (Flt.finite neg n k).cands := by
          rw [cands, mem_leaveOut]; exact ⟨by simp, fun h => h0 h.symm⟩
        rw [h] at this; cases this
  · rintro rfl; rfl

/-- `-2.5` gives `0.0`, `2.5` and `-2.0`; `-0.0` gives `0.0` alone. -/
example : (Flt.finite true 5 1).cands = [zero, .finite false 5 1, .finite true 2 0] ∧
    (Flt.finite true 0 0).cands = [zero] ∧ (Flt.finite false 1 1).cands = [zero] := by decide

end Flt

end Stilt.Recovery
