import Stilt.FloatText

/-!
# Decimals and floats as exact numbers

`c × 10^p` and `m × 2^e` as rationals, and the comparison that the model prints floats with,
which it makes on natural numbers: `compareScaled_lt`, `compareScaled_eq` and `compareScaled_gt`
prove that it compares the two exact values. `readsBack_iff` states the rounding interval of a
float in those terms.
-/

namespace Stilt.Coverage

/-- `c × 10^p`. -/
def dec (c : Nat) (p : Int) : Rat := c * (10 : Rat) ^ p

/-- `m × 2^e`. -/
def bin (m : Nat) (e : Int) : Rat := m * (2 : Rat) ^ e

theorem pow_toNat {b : Rat} (hb : b ≠ 0) (p : Int) : b ^ p * b ^ (-p).toNat = b ^ p.toNat := by
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add hb]
  congr 1
  omega

/-- A larger power is a smaller one times a natural number. -/
theorem pow_split {b : Nat} (hb : b ≠ 0) {e e' : Int} (h : e' ≤ e) :
    (b : Rat) ^ e = (b : Rat) ^ e' * ((b ^ (e - e').toNat : Nat) : Rat) := by
  have hb' : (b : Rat) ≠ 0 := by exact_mod_cast hb
  rw [Rat.natCast_pow, ← Rat.zpow_natCast, ← Rat.zpow_add hb']
  congr 1
  omega

theorem dec_pow_pos (p : Int) : (0 : Rat) < 10 ^ p := Rat.zpow_pos (by decide)

theorem bin_pow_pos (e : Int) : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide)

private theorem scale (a : Nat) (p : Int) (b : Nat) (q : Int) : ∃ K : Rat, 0 < K ∧
    dec a p * K = ((a * 10 ^ p.toNat * 2 ^ (-q).toNat : Nat) : Rat) ∧
    bin b q * K = ((b * 2 ^ q.toNat * 10 ^ (-p).toNat : Nat) : Rat) := by
  have h10 := pow_toNat (b := 10) (by decide) p
  have h2 := pow_toNat (b := 2) (by decide) q
  refine ⟨2 ^ (-q).toNat * 10 ^ (-p).toNat, ?_, ?_, ?_⟩
  · exact Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
  · simp only [dec, Rat.natCast_mul, Rat.natCast_pow]
    rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((2 : Nat) : Rat) = 2 from rfl, ← h10]
    grind
  · simp only [bin, Rat.natCast_mul, Rat.natCast_pow]
    rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((2 : Nat) : Rat) = 2 from rfl, ← h2]
    grind

theorem compareScaled_lt {a : Nat} {p : Int} {b : Nat} {q : Int} :
    compareScaled a p b q = .lt ↔ dec a p < bin b q := by
  obtain ⟨K, hK, ha, hb⟩ := scale a p b q
  rw [compareScaled, Nat.compare_eq_lt, ← Rat.natCast_lt_natCast, ← ha, ← hb, Rat.mul_lt_mul_right hK]

theorem compareScaled_gt {a : Nat} {p : Int} {b : Nat} {q : Int} :
    compareScaled a p b q = .gt ↔ bin b q < dec a p := by
  obtain ⟨K, hK, ha, hb⟩ := scale a p b q
  rw [compareScaled, Nat.compare_eq_gt, ← Rat.natCast_lt_natCast, ← ha, ← hb, Rat.mul_lt_mul_right hK]

theorem compareScaled_eq {a : Nat} {p : Int} {b : Nat} {q : Int} :
    compareScaled a p b q = .eq ↔ dec a p = bin b q := by
  have h1 := compareScaled_lt (a := a) (p := p) (b := b) (q := q)
  have h2 := compareScaled_gt (a := a) (p := p) (b := b) (q := q)
  cases h : compareScaled a p b q <;> simp only [h, reduceCtorEq, true_iff, false_iff] at h1 h2 ⊢ <;> grind

/-- **The decimals that read back as `m × 2^e`**: those less than half a unit of the last place
away, a quarter below when `lower`, and those exactly so far when `m` is even. -/
theorem readsBack_iff {m : Nat} (hm : 0 < m) (e : Int) (lower : Bool) (c : Nat) (p : Int) :
    FloatDigits.readsBack m e lower c p = true ↔
      (bin m e - (if lower then 1 / 4 else 1 / 2) * 2 ^ e < dec c p ∨
        m % 2 = 0 ∧ dec c p = bin m e - (if lower then 1 / 4 else 1 / 2) * 2 ^ e) ∧
      (dec c p < bin m e + 1 / 2 * 2 ^ e ∨ m % 2 = 0 ∧ dec c p = bin m e + 1 / 2 * 2 ^ e) := by
  have h4 : (2 : Rat) ^ e = 4 * 2 ^ (e - 2) := by
    rw [show e = e - 2 + 1 + 1 by omega, Rat.zpow_add_one (by decide), Rat.zpow_add_one (by decide),
      show e - 2 + 1 + 1 - 2 = e - 2 by omega]
    grind
  have hlo : bin (4 * m - (if lower then 1 else 2)) (e - 2) =
      bin m e - (if lower then 1 / 4 else 1 / 2) * 2 ^ e := by
    have h : 4 * m - (if lower then 1 else 2) + (if lower then 1 else 2) = 4 * m := by split <;> omega
    generalize 4 * m - (if lower then 1 else 2) = n at *
    have h := congrArg (Nat.cast (R := Rat)) h
    simp only [Rat.natCast_add, Rat.natCast_mul] at h
    rw [bin, bin, h4]
    cases lower <;> simp at h ⊢ <;> grind
  have hhi : bin (4 * m + 2) (e - 2) = bin m e + 1 / 2 * 2 ^ e := by
    rw [bin, bin, h4]
    simp
    grind
  simp only [FloatDigits.readsBack, Bool.and_eq_true, decide_eq_true_eq, compareScaled_gt, compareScaled_lt,
    compareScaled_eq, hlo, hhi]
  grind

end Stilt.Coverage
