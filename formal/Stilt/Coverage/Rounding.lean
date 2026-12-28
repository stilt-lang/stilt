import Stilt.Coverage.Scale

/-!
# Rounding to the nearest float

`Finite` gives the finite floats of a format, each with the one significand and exponent that its
bits hold, and `Nearest` says that a float is the one that a number rounds to: no other is nearer,
and of two as near it is the even one (numbers.ieee-754). `readsBack_nearest` proves that the
interval that the model prints floats with holds exactly the decimals that round to the float.

The floats go on past the format's largest here. A number whose nearest is past it rounds to an
infinity, which is how IEEE 754 defines overflow.
-/

namespace Stilt.Coverage

/-- `m × 2^e` is a float of the format, `m` and `e` as its bits give them: a normal one has its
leading bit set, and the others, the subnormals and zero, have the least exponent. -/
structure Finite (F : BinaryFormat) (m : Nat) (e : Int) : Prop where
  fits : m < 2 ^ (F.bits + 1)
  least : F.minExp ≤ e
  normal : 2 ^ F.bits ≤ m ∨ e = F.minExp

/-- How far `x` is from `y`. -/
def away (x y : Rat) : Rat := if x ≤ y then y - x else x - y

/-- **`x` rounds to `m × 2^e`, to nearest with ties to even** (numbers.ieee-754): no other float is
nearer, and when another is as near, `m` is even. -/
def Nearest (F : BinaryFormat) (x : Rat) (m : Nat) (e : Int) : Prop :=
  ∀ m' e', Finite F m' e' → away x (bin m e) ≤ away x (bin m' e') ∧
    (away x (bin m e) = away x (bin m' e') → bin m' e' = bin m e ∨ m % 2 = 0)

variable {F : BinaryFormat} {m m' : Nat} {e e' : Int}

theorem two_step (e : Int) : (2 : Rat) ^ e = 2 * 2 ^ (e - 1) := by
  conv => lhs; rw [show e = e - 1 + 1 by omega, Rat.zpow_add_one (by decide)]
  grind

/-- A float with a smaller exponent is below every normal one with this exponent. -/
theorem below_normal (h' : Finite F m' e') (he : e' < e) :
    bin m' e' ≤ (2 ^ F.bits : Nat) * (2 : Rat) ^ e - 2 ^ (e - 1) := by
  have hp := bin_pow_pos e'
  have hs := pow_split (b := 2) (by decide) (show e' ≤ e - 1 by omega)
  have h1 : ((1 : Nat) : Rat) ≤ ((2 ^ (e - 1 - e').toNat : Nat) : Rat) :=
    Rat.natCast_le_natCast.2 Nat.one_le_two_pow
  have hm : ((m' + 1 : Nat) : Rat) ≤ ((2 * 2 ^ F.bits : Nat) : Rat) := by
    refine Rat.natCast_le_natCast.2 ?_
    have := h'.fits
    rw [Nat.pow_succ] at this
    omega
  have h2 := two_step e
  have h3 : ((1 : Nat) : Rat) ≤ ((2 * 2 ^ F.bits : Nat) : Rat) :=
    Rat.natCast_le_natCast.2 (by have := Nat.one_le_two_pow (n := F.bits); omega)
  rw [show ((1 : Nat) : Rat) = 1 from rfl] at h3
  rw [show ((2 : Nat) : Rat) = 2 from rfl] at hs
  generalize ((2 ^ (e - 1 - e').toNat : Nat) : Rat) = j at *
  have ha : (m' : Rat) * 2 ^ e' ≤ (((2 * 2 ^ F.bits : Nat) : Rat) - 1) * 2 ^ e' :=
    Rat.mul_le_mul_of_nonneg_right (by simp at hm; grind) (Rat.le_of_lt hp)
  have hb : (((2 * 2 ^ F.bits : Nat) : Rat) - 1) * 2 ^ e' ≤
      (((2 * 2 ^ F.bits : Nat) : Rat) - 1) * 2 ^ (e - 1) := by
    refine Rat.mul_le_mul_of_nonneg_left ?_ (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hp)
    simp at this
    grind
  have hc : ((2 * 2 ^ F.bits : Nat) : Rat) = 2 * ((2 ^ F.bits : Nat) : Rat) := by simp
  rw [bin]
  refine Rat.le_trans ha (Rat.le_trans hb ?_)
  rw [hc, h2]
  grind

/-- A float with no smaller exponent is a whole number of units of the last place. -/
theorem units_of (he : e ≤ e') : ∃ N : Nat, bin m' e' = (N : Rat) * 2 ^ e := by
  refine ⟨m' * 2 ^ (e' - e).toNat, ?_⟩
  rw [bin, show ((2 : Rat)) = ((2 : Nat) : Rat) from rfl, pow_split (b := 2) (by decide) he, Rat.natCast_mul]
  grind

/-- **The next float up is one unit of the last place away.** -/
theorem next_above (h : Finite F m e) (h' : Finite F m' e') (hlt : bin m e < bin m' e') :
    bin m e + 2 ^ e ≤ bin m' e' := by
  have hp := bin_pow_pos e
  rcases Int.lt_or_le e' e with he | he
  · have hn := h.normal.resolve_right (by have := h'.least; omega)
    have := below_normal h' he
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hn) (Rat.le_of_lt hp)
    have := bin_pow_pos (e - 1)
    simp only [bin] at *
    grind
  · obtain ⟨N, hN⟩ := units_of (m' := m') he
    rw [hN, bin] at hlt
    rw [hN, bin]
    have : m + 1 ≤ N := Rat.natCast_lt_natCast.1 ((Rat.mul_lt_mul_right hp).1 hlt)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 this) (Rat.le_of_lt hp)
    simp at this
    grind

/-- **The next float down is one unit of the last place away, or half of one below a power of two**
whose exponent isn't the least. -/
theorem next_below (h : Finite F m e) (h' : Finite F m' e') (hlt : bin m' e' < bin m e) :
    bin m' e' ≤ bin m e - (if m = 2 ^ F.bits ∧ F.minExp < e then 1 / 2 else 1) * 2 ^ e := by
  have hp := bin_pow_pos e
  rcases Int.lt_or_le e' e with he | he
  · have hn := h.normal.resolve_right (by have := h'.least; omega)
    have hb := below_normal h' he
    have h2 := two_step e
    have hq := bin_pow_pos (e - 1)
    split
    · rename_i hm
      rw [hm.1]
      simp only [bin] at *
      grind
    · rename_i hm
      have : 2 ^ F.bits + 1 ≤ m := by
        have := h'.least
        have : m ≠ 2 ^ F.bits := fun hm' => hm ⟨hm', by omega⟩
        omega
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 this) (Rat.le_of_lt hp)
      rw [Rat.natCast_add] at h1
      simp only [bin] at *
      grind
  · obtain ⟨N, hN⟩ := units_of (m' := m') he
    rw [hN, bin] at hlt
    rw [hN]
    have : N + 1 ≤ m := Rat.natCast_lt_natCast.1 ((Rat.mul_lt_mul_right hp).1 hlt)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 this) (Rat.le_of_lt hp)
    rw [Rat.natCast_add] at this
    simp only [bin] at *
    split <;> grind

/-- There is a float one unit of the last place up. -/
theorem exists_above (h : Finite F m e) : ∃ m' e', Finite F m' e' ∧ bin m' e' = bin m e + 2 ^ e := by
  by_cases hm : m + 1 < 2 ^ (F.bits + 1)
  · exact ⟨m + 1, e, ⟨hm, h.least, h.normal.imp_left (by omega)⟩, by simp [bin]; grind⟩
  · refine ⟨2 ^ F.bits, e + 1, ⟨by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := F.bits); omega,
      by have := h.least; omega, .inl (Nat.le_refl _)⟩, ?_⟩
    have : m + 1 = 2 ^ F.bits * 2 := by have := h.fits; rw [Nat.pow_succ] at *; omega
    have := congrArg (Nat.cast (R := Rat)) this
    rw [Rat.natCast_mul, Rat.natCast_add] at this
    rw [bin, bin, Rat.zpow_add_one (by decide)]
    grind

/-- There is a float down, one unit of the last place away or half of one. -/
theorem exists_below (h : Finite F m e) (hm : 0 < m) : ∃ m' e', Finite F m' e' ∧
    bin m' e' = bin m e - (if m = 2 ^ F.bits ∧ F.minExp < e then 1 / 2 else 1) * 2 ^ e := by
  split
  · rename_i hc
    refine ⟨2 ^ (F.bits + 1) - 1, e - 1, ⟨by have := Nat.one_le_two_pow (n := F.bits + 1); omega, by omega, .inl ?_⟩, ?_⟩
    · have := Nat.one_le_two_pow (n := F.bits)
      rw [Nat.pow_succ]
      omega
    · have h1 : 2 ^ (F.bits + 1) - 1 + 1 = 2 ^ F.bits * 2 := by
        have := Nat.one_le_two_pow (n := F.bits + 1)
        rw [Nat.pow_succ] at *
        omega
      have h2 := two_step e
      rw [hc.1]
      generalize 2 ^ (F.bits + 1) - 1 = a at *
      have := congrArg (Nat.cast (R := Rat)) h1
      rw [Rat.natCast_mul, Rat.natCast_add] at this
      rw [bin, bin]
      grind
  · rename_i hc
    refine ⟨m - 1, e, ⟨by have := h.fits; omega, h.least, ?_⟩, ?_⟩
    · have := h.normal
      have := h.least
      by_cases he : e = F.minExp
      · exact .inr he
      · exact .inl (by omega)
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, bin, bin, Rat.natCast_add]
      grind

/-- **A decimal reads back as a float exactly when it rounds to it, to nearest with ties to even**
(numbers.printing-floats, numbers.ieee-754). -/
theorem readsBack_nearest (h : Finite F m e) (hm : 0 < m) (c : Nat) (p : Int) :
    FloatDigits.readsBack m e (decide (m = 2 ^ F.bits ∧ F.minExp < e)) c p = true ↔ Nearest F (dec c p) m e := by
  rw [readsBack_iff hm]
  have hp := bin_pow_pos e
  simp only [decide_eq_true_eq]
  constructor
  · intro hr m' e' h'
    have ht : bin m' e' < bin m e ∨ bin m' e' = bin m e ∨ bin m e < bin m' e' := by grind
    rcases ht with hlt | heq | hlt
    · have := next_below h h' hlt
      unfold away
      split at hr <;> rename_i hc <;> simp only [hc, and_self, ↓reduceIte] at this <;> grind
    · exact ⟨by rw [heq]; exact Rat.le_refl, fun _ => .inl heq⟩
    · have := next_above h h' hlt
      unfold away
      split at hr <;> grind
  · intro hn
    obtain ⟨m₁, e₁, h₁, hv₁⟩ := exists_above h
    obtain ⟨m₂, e₂, h₂, hv₂⟩ := exists_below h hm
    have ha := hn m₁ e₁ h₁
    have hb := hn m₂ e₂ h₂
    rw [hv₁] at ha
    rw [hv₂] at hb
    unfold away at ha hb
    by_cases hc : m = 2 ^ F.bits ∧ F.minExp < e
    · rw [ite_eq_left hc] at hb ⊢
      constructor <;> grind
    · rw [ite_eq_right hc] at hb ⊢
      constructor <;> grind

end Stilt.Coverage
