import Stilt.Recovery.Draws
import Stilt.Theorems

/-!
# The scalars that a case generates

What the table of tests.generated-scalars gives at a size, from the numbers that it draws, and
the boundary values of tests.boundary-values. The draws are arguments here: `Draws` says where
they come from.

`genInt_contains` and `genStr_valid` prove that every value the table can give is one of its
type, at every size that a case has: `below(2s + 1) - s` stays within `i8` because no size is
above 99. `scalarOf_bijective` proves that skipping the surrogates gives each scalar value once.
The floats are those of the core model, whose bits Lean doesn't compute with, so only their
type is stated.
-/

namespace Stilt.Recovery

/-! ## Integers -/

/-- The boundary values of an integer type, in order (tests.boundary-values).

Missing from tests.boundary-values: those of the float types. -/
def boundary (k : IntTy) : List Int :=
  if k.signed then [0, 1, -1, k.min, k.max, k.min + 1, k.max - 1] else [0, 1, k.max, k.max - 1]

/-- The boundary values are of the type, and no two are the same. -/
theorem boundary_spec (k : IntTy) : (∀ n ∈ boundary k, k.Contains n) ∧ (boundary k).Nodup := by
  cases k <;> decide

/-- An integer at size `s`, from `k = below(4)` and the draw after it. -/
def genInt (t : IntTy) (s : Nat) (k : Nat) (draw : Word) : Int :=
  if k = 0 then (boundary t)[draw.toNat % (boundary t).length]?.getD 0
  else if k ≤ 2 then
    if t.signed then (draw.toNat % (2 * s + 1) : Nat) - (s : Int) else (draw.toNat % (s + 1) : Nat)
  else t.ofBits (draw.setWidth t.bits)

/-- **Every integer that a case generates is of its type** (tests.generated-scalars), at each of
the sizes, 0 to 99. -/
theorem genInt_contains (t : IntTy) {s : Nat} (hs : s ≤ 99) (k : Nat) (draw : Word) :
    t.Contains (genInt t s k draw) := by
  unfold genInt
  split
  · have hl : 0 < (boundary t).length := by cases t <;> decide
    have hi := Nat.mod_lt draw.toNat hl
    rw [List.getElem?_eq_getElem hi]
    exact (boundary_spec t).1 _ (List.getElem_mem hi)
  · split
    · have h1 := Nat.mod_lt draw.toNat (show 0 < 2 * s + 1 by omega)
      have h2 := Nat.mod_lt draw.toNat (show 0 < s + 1 by omega)
      generalize draw.toNat % (2 * s + 1) = a at h1
      generalize draw.toNat % (s + 1) = b at h2
      cases t <;> simp [IntTy.signed, IntTy.Contains, IntTy.min, IntTy.max, IntTy.bits] <;> omega
    · exact IntTy.ofBits_contains t _

/-- At size 100, the table would give 100 for an `i8`, and at size 128 a value that no `i8` is:
the sizes stop well before. -/
example : IntTy.Contains .i8 (genInt .i8 100 1 200) ∧ ¬IntTy.Contains .i8 (genInt .i8 128 1 256) := by
  decide

/-! ## Strings -/

/-- A scalar value: a code point that isn't a surrogate. -/
def IsScalar (v : Nat) : Prop := v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)

instance (v : Nat) : Decidable (IsScalar v) := by unfold IsScalar; infer_instance

/-- `v`, plus `0x800` when it is at least `0xD800`, which skips the surrogates. -/
def scalarOf (v : Nat) : Nat := if 0xD800 ≤ v then v + 0x800 else v

/-- A scalar value, from `k = below(4)` and the draw after it. -/
def genScalar (k : Nat) (draw : Word) : Nat :=
  if k ≤ 1 then 0x20 + draw.toNat % 95
  else if k = 2 then draw.toNat % 128
  else scalarOf (draw.toNat % 0x10F800)

/-- **Skipping the surrogates gives every scalar value, and each from one number**
(tests.generated-scalars). -/
theorem scalarOf_bijective :
    (∀ v < 0x10F800, IsScalar (scalarOf v)) ∧
    (∀ v w, scalarOf v = scalarOf w → v = w) ∧
    ∀ u, IsScalar u → ∃ v < 0x10F800, scalarOf v = u := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; unfold IsScalar scalarOf; split <;> omega
  · intro v w h; unfold scalarOf at h; split at h <;> split at h <;> omega
  · intro u hu
    unfold IsScalar at hu
    by_cases h : u < 0xD800
    · exact ⟨u, by omega, by unfold scalarOf; split <;> omega⟩
    · exact ⟨u - 0x800, by omega, by unfold scalarOf; split <;> omega⟩

/-- Every character that a case generates is a scalar value. -/
theorem genStr_valid (k : Nat) (draw : Word) : IsScalar (genScalar k draw) := by
  unfold genScalar
  split
  · have := Nat.mod_lt draw.toNat (show 0 < 95 by omega)
    unfold IsScalar; omega
  · split
    · have := Nat.mod_lt draw.toNat (show 0 < 128 by omega)
      unfold IsScalar; omega
    · exact scalarOf_bijective.1 _ (Nat.mod_lt _ (by omega))

/-! ## At size 0 -/

/-- At size 0, the small integers are 0 alone. -/
theorem genInt_zero (t : IntTy) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 2) (draw : Word) :
    genInt t 0 k draw = 0 := by
  unfold genInt
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  split <;> simp [Nat.mod_one]

end Stilt.Recovery
