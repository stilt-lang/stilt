import Stilt.Ops

/-!
# What the operators on integers compute, and when each panics

The model's integer operators check their results against the type, or compute on bits. This file
proves what chapter 6 says of them: `+`, `-`, `*`, `/`, `%` and unary `-` each give the exact
result, or panic in the cases that numbers.integer-panics lists and in no other; `/` and `%` give
the one quotient that truncates toward zero and the remainder with the dividend's sign
(numbers.division-and-remainder).
-/

namespace Stilt.Coverage

variable {k : IntTy}

theorem min_signed (h : k.signed = true) : k.min = -2 ^ (k.bits - 1) := by simp [IntTy.min, h]

theorem contains_nat {n : Int} (h : k.signed = false) : k.Contains n ↔ 0 ≤ n ∧ n < 2 ^ k.bits := by
  simp only [IntTy.Contains, IntTy.min, IntTy.max, h, Bool.false_eq_true, ↓reduceIte]
  omega

theorem contains_int {n : Int} (h : k.signed = true) :
    k.Contains n ↔ -2 ^ (k.bits - 1) ≤ n ∧ n < 2 ^ (k.bits - 1) := by
  simp only [IntTy.Contains, IntTy.min, IntTy.max, h, ↓reduceIte]
  omega

/-! ## Results out of range -/

/-- What an operator gives whose exact result is `n`: `n` when the type holds it, and otherwise
a panic of the kind `overflow`. -/
def Exact (k : IntTy) (n : Int) (r : Except Fault Int) : Prop :=
  (k.Contains n → r = .ok n) ∧ (¬ k.Contains n → r = .error (.panic .overflow))

theorem check_exact (k : IntTy) (n : Int) : Exact k n (k.check n) :=
  ⟨fun h => by rw [IntTy.check, ite_eq_left h], fun h => by rw [IntTy.check, ite_eq_right h]⟩

/-- **`+`, `-` and `*` give the exact result, or panic with `overflow` when their type doesn't hold
it** (numbers.integer-panics). -/
theorem sum_exact (k : IntTy) (a b : Int) : Exact k (a + b) (k.arith .add a b) ∧
    Exact k (a - b) (k.arith .sub a b) ∧ Exact k (a * b) (k.arith .mul a b) :=
  ⟨check_exact .., check_exact .., check_exact ..⟩

/-- **Unary `-` panics on the least value of a signed type, with `overflow`, and on no other
value** (numbers.integer-panics). -/
theorem neg_panics {a : Int} (hs : k.signed = true) (ha : k.Contains a) :
    k.check (-a) = if a = k.min then .error (.panic .overflow) else .ok (-a) := by
  rw [contains_int hs] at ha
  rw [min_signed hs, IntTy.check]
  split <;> rename_i h <;> rw [contains_int hs] at h <;> split <;> first | rfl | omega

/-- The quotient fits its type, but for the least value of a signed type divided by `-1`. -/
theorem contains_tdiv {a b : Int} (ha : k.Contains a) (hb : k.Contains b) (h0 : b ≠ 0) :
    k.Contains (a.tdiv b) ↔ ¬ (k.signed = true ∧ a = k.min ∧ b = -1) := by
  have hq := Int.natAbs_tdiv a b
  rw [show a.natAbs.div b.natAbs = a.natAbs / b.natAbs from rfl] at hq
  cases hs : k.signed
  · rw [contains_nat hs] at *
    have h := Int.tdiv_nonneg ha.1 hb.1
    have := Nat.div_le_self a.natAbs b.natAbs
    simp only [Bool.false_eq_true, false_and, not_false_iff, iff_true]
    omega
  · rw [contains_int hs] at *
    have hM : (0 : Int) < 2 ^ (k.bits - 1) := Int.pow_pos (by decide)
    rw [min_signed hs]
    generalize (2 : Int) ^ (k.bits - 1) = M at *
    by_cases h1 : b = -1
    · subst h1
      rw [Int.tdiv_neg, Int.tdiv_one]
      simp only [true_and, and_true]
      omega
    · by_cases h2 : b = 1
      · subst h2
        rw [Int.tdiv_one]
        omega
      · have : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by decide)
        simp only [h1, and_false, not_false_iff, iff_true]
        omega

/-- **`/` and `%` panic with `divide-by-zero` when the divisor is 0, with `overflow` for the least
value of a signed type by `-1`, and otherwise give the quotient and the remainder**
(numbers.integer-panics). -/
theorem division_panics {a b : Int} (ha : k.Contains a) (hb : k.Contains b) :
    k.arith .div a b = (if b = 0 then .error (.panic .divideByZero)
      else if k.signed = true ∧ a = k.min ∧ b = -1 then .error (.panic .overflow)
      else .ok (a.tdiv b)) ∧
    k.arith .rem a b = (if b = 0 then .error (.panic .divideByZero)
      else if k.signed = true ∧ a = k.min ∧ b = -1 then .error (.panic .overflow)
      else .ok (a.tmod b)) := by
  simp only [IntTy.arith, IntTy.within, ha, hb, and_self, ↓reduceIte, IntTy.check]
  by_cases h0 : b = 0
  · simp [h0]
  · have h := contains_tdiv ha hb h0
    simp only [h0, ↓reduceIte]
    by_cases hc : k.Contains (a.tdiv b)
    · simp only [hc, ↓reduceIte, h.1 hc, and_self]
    · have he := Decidable.not_not.1 (mt h.2 hc)
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left he, ite_eq_left he]
      exact ⟨rfl, rfl⟩

/-! ## The quotient and the remainder -/

/-- **`q` is `a` divided by `b` truncated toward zero, and `r` has the dividend's sign**
(numbers.division-and-remainder): `a` is `b` times `q` and `r` more, `r` is closer to zero than
`b`, and `r` is on the dividend's side of zero. -/
structure Truncates (a b q r : Int) : Prop where
  sum : b * q + r = a
  small : r.natAbs < b.natAbs
  after : 0 ≤ a → 0 ≤ r
  before : a ≤ 0 → r ≤ 0

/-- **`/` and `%` are the quotient and the remainder of a division that truncates, and the only
ones** (numbers.division-and-remainder). -/
theorem truncates_iff {a b q r : Int} (hb : b ≠ 0) : Truncates a b q r ↔ q = a.tdiv b ∧ r = a.tmod b := by
  have pos : ∀ {a q r : Int}, 0 ≤ a → Truncates a b q r → q = a.tdiv b ∧ r = a.tmod b := by
    intro a q r ha h
    have := (Int.tdiv_tmod_unique (r := r) (q := q) ha hb).2 ⟨by have := h.sum; omega, h.after ha, by
      have := h.small; have := h.after ha; omega⟩
    exact ⟨this.1.symm, this.2.symm⟩
  constructor
  · intro h
    rcases Int.le_total 0 a with ha | ha
    · exact pos ha h
    · have := pos (a := -a) (q := -q) (r := -r) (by omega)
        ⟨by rw [Int.mul_neg]; have := h.sum; omega, by have := h.small; omega,
          fun _ => by have := h.before ha; omega, fun h' => by have := h.after (by omega); omega⟩
      rw [Int.neg_tdiv, Int.neg_tmod] at this
      omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨Int.mul_tdiv_add_tmod a b, ?_, fun h => Int.tmod_nonneg b h, fun h => ?_⟩
    · rw [Int.natAbs_tmod]
      exact Nat.mod_lt _ (by omega)
    · have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
      rw [Int.neg_tmod] at this
      omega

/-- The quotient is the one of the magnitudes, with the sign that the operands give it. -/
theorem quotient_magnitude (a b : Int) : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b

example : IntTy.i64.arith .div (-7) 2 = .ok (-3) ∧ IntTy.i64.arith .rem (-7) 2 = .ok (-1) ∧
    IntTy.i64.arith .div 7 (-2) = .ok (-3) ∧ IntTy.i64.arith .rem 7 (-2) = .ok 1 ∧
    IntTy.i64.arith .div (-7) (-2) = .ok 3 ∧ IntTy.i64.arith .rem (-7) (-2) = .ok (-1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : IntTy.i8.arith .div (-128) (-1) = .error (.panic .overflow) ∧
    IntTy.i8.arith .rem (-128) (-1) = .error (.panic .overflow) ∧
    IntTy.i8.arith .rem 5 0 = .error (.panic .divideByZero) ∧
    IntTy.i8.arith .mul 16 8 = .error (.panic .overflow) ∧
    IntTy.i8.arith .mul (-16) 8 = .ok (-128) ∧
    IntTy.u8.arith .sub 1 2 = .error (.panic .overflow) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Stilt.Coverage
