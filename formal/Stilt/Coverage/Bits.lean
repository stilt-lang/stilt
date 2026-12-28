import Stilt.Coverage.Integers

/-!
# What the operators on bits compute

Wrapping is the reduction modulo two to the width, to the one integer of the type that differs
from the exact result by a multiple of it (numbers.wrapping, numbers.wrapping-conversions).
`<<` multiplies by a power of two and wraps. `>>` divides by one and rounds down, which on a
signed type is the arithmetic shift and on an unsigned one the logical one (numbers.shifts).
The bitwise operators act on each bit of their operands (numbers.bitwise-operators).
-/

namespace Stilt.Coverage

variable {k : IntTy}

theorem bits_pos (k : IntTy) : 0 < k.bits := by cases k <;> decide

theorem two_halves (k : IntTy) : (2 : Int) ^ k.bits = 2 * 2 ^ (k.bits - 1) := by
  have := bits_pos k
  rw [← Int.pow_succ', show k.bits - 1 + 1 = k.bits by omega]

/-- A type holds one integer of each class modulo two to its width. -/
theorem contains_unique {m n : Int} (hm : k.Contains m) (hn : k.Contains n) (h : (2 : Int) ^ k.bits ∣ m - n) :
    m = n := by
  obtain ⟨c, hc⟩ := h
  have h2 := two_halves k
  have hM : (0 : Int) < 2 ^ (k.bits - 1) := Int.pow_pos (by decide)
  have : (m - n).natAbs < 2 ^ k.bits := by
    have h3 : ((2 ^ k.bits : Nat) : Int) = 2 ^ k.bits := by simp
    cases hs : k.signed
    · rw [contains_nat hs] at hm hn; omega
    · rw [contains_int hs] at hm hn; omega
  have h0 : m - n = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨c, hc⟩ ?_
    simpa [Int.natAbs_pow] using this
  omega

/-- **Wrapping gives the one integer of the type that differs from the exact result by a multiple
of two to the type's width** (numbers.wrapping, numbers.wrapping-conversions). -/
theorem wrap_iff {m n : Int} : k.wrap n = m ↔ k.Contains m ∧ (2 : Int) ^ k.bits ∣ m - n := by
  have hd : (2 : Int) ^ k.bits ∣ k.wrap n - n := by
    unfold IntTy.wrap IntTy.ofBits IntTy.toBits
    split
    · rw [BitVec.toInt_ofInt]
      simpa using Int.dvd_bmod_sub_self (x := n) (m := 2 ^ k.bits)
    · rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp [Int.pow_ne_zero]))]
      simpa using Int.dvd_emod_sub_self (x := n) (m := 2 ^ k.bits)
  constructor
  · rintro rfl
    exact ⟨k.ofBits_contains _, hd⟩
  · rintro ⟨hc, h⟩
    exact contains_unique (k.ofBits_contains _) hc (by have := Int.dvd_sub hd h; rwa [show
      k.wrap n - n - (m - n) = k.wrap n - m by omega] at this)

/-- A value that the type holds wraps to itself. -/
theorem wrap_self {n : Int} (h : k.Contains n) : k.wrap n = n :=
  wrap_iff.2 ⟨h, by simp⟩

theorem ofBits_toBits (n : Int) : k.ofBits (k.toBits n) = k.wrap n := rfl

/-! ## Shifts -/

/-- **A shift panics with `overflow` when its amount is negative or at least the width of the left
operand's type, and then only** (numbers.shift-amounts). -/
theorem shift_panics (o : Shift) (a b : Int) :
    k.shift o a b = .error (.panic .overflow) ↔ b < 0 ∨ k.bits ≤ b := by
  unfold IntTy.shift
  split <;> simp_all

theorem toBits_shiftLeft (a : Int) (n : Nat) : k.toBits a <<< n = k.toBits (a * 2 ^ n) := by
  rw [IntTy.toBits, IntTy.toBits, BitVec.ofInt_mul, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  have : ((2 : Int) ^ n % ((2 ^ k.bits : Nat) : Int)) = ((2 ^ n % 2 ^ k.bits : Nat) : Int) := by simp
  rw [this, Int.toNat_natCast]

/-- **`a << b` is `a` times two to the `b`, wrapped: the bits past the type's width are discarded**
(numbers.shifts). -/
theorem shiftLeft_eq {a b : Int} (h0 : 0 ≤ b) (hb : b < k.bits) :
    k.shift .left a b = .ok (k.wrap (a * 2 ^ b.toNat)) := by
  rw [IntTy.shift, ite_eq_right (by omega)]
  simp only [toBits_shiftLeft, ofBits_toBits]

/-- **`a >> b` is `a` divided by two to the `b`, rounded down**, on a signed type and on an unsigned
one (numbers.shifts). So a negative `a` keeps its sign. -/
theorem shiftRight_eq {a b : Int} (ha : k.Contains a) (h0 : 0 ≤ b) (hb : b < k.bits) :
    k.shift .right a b = .ok (a / 2 ^ b.toNat) := by
  rw [IntTy.shift, ite_eq_right (by omega)]
  have hw : k.ofBits (k.toBits a) = a := wrap_self ha
  simp only [IntTy.ofBits] at hw ⊢
  cases hs : k.signed
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, hw]
    simp
  · simp only [hs, ↓reduceIte] at hw ⊢
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, hw]
    simp

example : IntTy.i8.shift .right (-7) 1 = .ok (-4) ∧ IntTy.u8.shift .right 249 1 = .ok 124 ∧
    IntTy.i8.shift .left 65 1 = .ok (-126) ∧ IntTy.u8.shift .left 1 8 = .error (.panic .overflow) ∧
    IntTy.u8.shift .left 1 (-1) = .error (.panic .overflow) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Bit by bit -/

/-- The bit `i` of an integer at a type, from the lowest. -/
def bitOf (k : IntTy) (n : Int) (i : Nat) : Bool := (k.toBits n).getLsbD i

theorem toBits_ofBits (x : BitVec k.bits) : k.toBits (k.ofBits x) = x := by
  unfold IntTy.toBits IntTy.ofBits
  split
  · exact BitVec.ofInt_toInt
  · simp

/-- **`&`, `|`, `^` and `!` act on each bit** (numbers.bitwise-operators). -/
theorem bitwise_bits (a b : Int) {i : Nat} (hi : i < k.bits) :
    let bit := fun x : BitVec k.bits => bitOf k (k.ofBits x) i
    bit (Bitwise.and.bits (k.toBits a) (k.toBits b)) = (bitOf k a i && bitOf k b i) ∧
    bit (Bitwise.or.bits (k.toBits a) (k.toBits b)) = (bitOf k a i || bitOf k b i) ∧
    bit (Bitwise.xor.bits (k.toBits a) (k.toBits b)) = (bitOf k a i ^^ bitOf k b i) ∧
    bit (~~~ k.toBits a) = !bitOf k a i := by
  simp only [bitOf, toBits_ofBits, Bitwise.bits]
  simp [hi]

theorem ofBits_toNat (x : BitVec k.bits) : (2 : Int) ^ k.bits ∣ k.ofBits x - x.toNat := by
  unfold IntTy.ofBits
  split
  · rw [BitVec.toInt_eq_toNat_cond]
    split
    · simp
    · exact ⟨-1, by simp; omega⟩
  · simp

/-- `!a` is `-a - 1` on a signed type, and the greatest value less `a` on an unsigned one. -/
theorem complement_eq {a : Int} (ha : k.Contains a) :
    k.ofBits (~~~ k.toBits a) = if k.signed then -a - 1 else k.max - a := by
  have hw : k.ofBits (k.toBits a) = a := wrap_self ha
  have hc := k.ofBits_contains (~~~ k.toBits a)
  refine contains_unique hc ?_ ?_
  · cases hs : k.signed
    · rw [contains_nat hs] at *; simp [IntTy.max, hs]; omega
    · rw [contains_int hs] at *; simp; omega
  · obtain ⟨c, hc⟩ := ofBits_toNat (~~~ k.toBits a)
    obtain ⟨d, hd⟩ := ofBits_toNat (k.toBits a)
    have hn : (((~~~ k.toBits a).toNat : Nat) : Int) = 2 ^ k.bits - 1 - (k.toBits a).toNat := by
      have := (k.toBits a).isLt
      rw [BitVec.toNat_not, Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
      simp
    rw [hw] at hd
    cases hs : k.signed
    · exact ⟨c + d, by simp only [IntTy.max, hs, Bool.false_eq_true, ↓reduceIte, Int.mul_add]; omega⟩
    · exact ⟨c + d + 1, by simp only [↓reduceIte, Int.mul_add, Int.mul_one]; omega⟩

/-! ## Conversions between integer types -/

/-- **A conversion gives its target type, and not an `Option`, exactly when every value of the
source fits** (numbers.conversions): that is what the calculus's rule asks of the ranges. -/
theorem converts_iff {k k' : IntTy} :
    (k'.min ≤ k.min ∧ k.max ≤ k'.max) ↔ ∀ n, k.Contains n → k'.Contains n := by
  constructor
  · rintro ⟨h, h'⟩ n ⟨hn, hn'⟩
    exact ⟨by omega, by omega⟩
  · intro h
    have h0 := k.min_le_zero
    have h1 := k.zero_le_max
    exact ⟨(h k.min ⟨by omega, by omega⟩).1, (h k.max ⟨by omega, by omega⟩).2⟩

/-- The conversions between two integer types that give the target itself: a type to a wider one
of the same signedness, or an unsigned one to a wider signed one. -/
theorem converts_table : ∀ k k' : IntTy, (k'.min ≤ k.min ∧ k.max ≤ k'.max) ↔
    (k.signed = k'.signed ∧ k.bits ≤ k'.bits) ∨ (k.signed = false ∧ k'.signed = true ∧ k.bits < k'.bits) := by
  intro k k'
  cases k <;> cases k' <;> decide

end Stilt.Coverage
