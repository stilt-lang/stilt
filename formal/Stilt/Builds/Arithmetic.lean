/-!
# Arithmetic that a release build may not change

A release build prints what the program does (builds.same-meaning), so it may compute a number
another way only when every operand gives the same. `f64` arithmetic rounds each result, so two
operations made one, or taken in another order, may differ, and the C compiler is told to do
neither. Wrapping `i64` arithmetic is that of the integers modulo 2^64, so their order is free.
A checked sum's isn't, since another order may overflow where the program doesn't.

`roundTo53` is the rounding of an integer to an `f64`, to 53 bits and to the even of two that are
as near. It is all of `f64` arithmetic for the numbers here, which are integers in its range.
-/

namespace Stilt

namespace Builds

/-- A natural number rounded to its 53 highest bits, ties to even. -/
def roundNat (n : Nat) : Nat :=
  if n < 2 ^ 53 then n
  else
    let u := 2 ^ (n.log2 - 52)
    let q := n / u
    let r := n % u
    if 2 * r < u ∨ (2 * r = u ∧ q % 2 = 0) then q * u else (q + 1) * u

/-- An integer as an `f64` holds it. -/
def roundTo53 : Int → Int
  | .ofNat n => roundNat n
  | .negSucc n => -roundNat (n + 1)

/-- `a * b + c`, each operation rounded, as the program means it. -/
def mulThenAdd (a b c : Int) : Int := roundTo53 (roundTo53 (a * b) + c)

/-- `a * b + c` rounded once, as a machine's fused operation gives it. -/
def fusedMulAdd (a b c : Int) : Int := roundTo53 (a * b + c)

/-- **A multiplication and an addition aren't one operation**: with `a = b = 2^27 + 1` and
`c = -(2^54 + 2^28)`, the program gives 0 and the fused operation 1. -/
theorem fused_differs : ∃ a b c : Int, roundTo53 a = a ∧ roundTo53 b = b ∧ roundTo53 c = c ∧
    mulThenAdd a b c = 0 ∧ fusedMulAdd a b c = 1 :=
  ⟨2 ^ 27 + 1, 2 ^ 27 + 1, -(2 ^ 54 + 2 ^ 28), by decide⟩

/-- **The order of `f64` sums counts**: `(2^53 + 1) + 1` is 2^53, and `2^53 + (1 + 1)` isn't. -/
theorem sum_order : ∃ a b c : Int, roundTo53 a = a ∧ roundTo53 b = b ∧ roundTo53 c = c ∧
    roundTo53 (roundTo53 (a + b) + c) ≠ roundTo53 (a + roundTo53 (b + c)) :=
  ⟨2 ^ 53, 1, 1, by decide⟩

/-- **The order of wrapping sums and products doesn't.** -/
theorem wrapping_order (a b c : Int64) : a + b + c = a + (b + c) ∧ a * b * c = a * (b * c) ∧
    a * (b + c) = a * b + a * c :=
  ⟨Int64.add_assoc a b c, Int64.mul_assoc a b c, Int64.mul_add⟩

/-- `a + b`, which panics when an `i64` doesn't hold it. -/
def checkedAdd (a b : Int) : Option Int :=
  if -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63 then some (a + b) else none

/-- **The order of checked sums counts**: `(1 + -1) + MAX` is `MAX`, and `1 + MAX + -1` panics. -/
theorem checked_order : ((checkedAdd 1 (-1)).bind fun s => checkedAdd s (2 ^ 63 - 1)) =
    some (2 ^ 63 - 1) ∧ ((checkedAdd 1 (2 ^ 63 - 1)).bind fun s => checkedAdd s (-1)) = none := by
  decide

end Builds

end Stilt
