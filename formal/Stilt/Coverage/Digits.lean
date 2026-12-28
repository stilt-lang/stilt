import Stilt.Coverage.Rounding

/-!
# The digits that a float prints with, at one length

For a number of digits, the model takes the two decimals of that precision around the float, and
picks the one to print. `pick_spec` proves that it picks the nearest of all the decimals of that
precision that read back, the even one of two as near, and that it picks none only when none reads
back. `decimalExponent_spec` proves that the exponent it starts from is the float's, for every
finite float of `f32` and `f64`.
-/

namespace Stilt.Coverage

/-- A decimal reads back as `m × 2^e`. -/
abbrev Back (m : Nat) (e : Int) (lower : Bool) (c : Nat) (p : Int) : Prop :=
  FloatDigits.readsBack m e lower c p = true

variable {m : Nat} {e : Int} {lower : Bool}

/-- A decimal between the float and one that reads back reads back. -/
theorem back_between (hm : 0 < m) {c c' : Nat} {p p' : Int} (h : Back m e lower c p)
    (hb : dec c p ≤ dec c' p' ∧ dec c' p' ≤ bin m e ∨ bin m e ≤ dec c' p' ∧ dec c' p' ≤ dec c p) :
    Back m e lower c' p' := by
  have hp := bin_pow_pos e
  rw [Back, readsBack_iff hm] at *
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> grind

/-- The float itself reads back. -/
theorem back_exact (hm : 0 < m) {c : Nat} {p : Int} (h : dec c p = bin m e) : Back m e lower c p := by
  have hp := bin_pow_pos e
  rw [Back, readsBack_iff hm]
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem dec_succ (c : Nat) (p : Int) : dec (c + 1) p = dec c p + 10 ^ p := by
  rw [dec, dec, Rat.natCast_add]
  grind

theorem dec_le {c c' : Nat} (p : Int) : dec c p ≤ dec c' p ↔ c ≤ c' := by
  constructor
  · intro h
    rcases Nat.lt_or_ge c' c with hc | hc
    · have := (Rat.mul_lt_mul_right (dec_pow_pos p)).2 (Rat.natCast_lt_natCast.2 hc)
      exact absurd h (Rat.not_le.2 this)
    · exact hc
  · exact fun h => Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (dec_pow_pos p))

/-- Twice the middle of `d` and `d + 1`. -/
theorem dec_middle (d : Nat) (p : Int) : dec (2 * d + 1) p = dec d p + dec (d + 1) p := by
  rw [dec, dec, dec, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]
  grind

theorem bin_double (m : Nat) (e : Int) : bin (2 * m) e = 2 * bin m e := by
  rw [bin, bin, Rat.natCast_mul]
  grind

/-- The nearest decimal of a precision to a float among those that read back, the even one of two
as near (numbers.float-digits). -/
structure Best (m : Nat) (e : Int) (lower : Bool) (p : Int) (c : Nat) : Prop where
  back : Back m e lower c p
  near : ∀ c', Back m e lower c' p → away (bin m e) (dec c p) ≤ away (bin m e) (dec c' p) ∧
    (away (bin m e) (dec c p) = away (bin m e) (dec c' p) → c' = c ∨ c % 2 = 0)

/-- **Of the decimals of a precision, the model picks the nearest that reads back, the even one of
two as near, and none only when none reads back** (numbers.float-digits). -/
theorem pick_spec (hm : 0 < m) {d : Nat} {p : Int} (hd : dec d p ≤ bin m e) (hd' : bin m e < dec (d + 1) p) :
    (∀ c, FloatDigits.pick m e lower d p = some c → (c = d ∨ c = d + 1) ∧ Best m e lower p c) ∧
    (FloatDigits.pick m e lower d p = none → ∀ c, ¬ Back m e lower c p) := by
  have side : ∀ c, c ≤ d ∧ dec c p ≤ dec d p ∨ d + 1 ≤ c ∧ dec (d + 1) p ≤ dec c p := by
    intro c
    rcases Nat.lt_or_ge d c with h | h
    · exact .inr ⟨h, (dec_le p).2 h⟩
    · exact .inl ⟨h, (dec_le p).2 h⟩
  have same : ∀ {c c'}, dec c p = dec c' p → c = c' := fun h =>
    Nat.le_antisymm ((dec_le p).1 (h ▸ Rat.le_refl)) ((dec_le p).1 (h ▸ Rat.le_refl))
  have lower' : ∀ {c}, c ≤ d → Back m e lower c p → Back m e lower d p := fun hc h =>
    back_between hm h (.inl ⟨(dec_le p).2 hc, hd⟩)
  have upper' : ∀ {c}, d + 1 ≤ c → Back m e lower c p → Back m e lower (d + 1) p := fun hc h =>
    back_between hm h (.inr ⟨Rat.le_of_lt hd', (dec_le p).2 hc⟩)
  have hmid := dec_middle d p
  have hdouble := bin_double m e
  -- Each of the two is the best when the other doesn't read back or is no nearer.
  have low : Back m e lower d p → (Back m e lower (d + 1) p → bin m e - dec d p < dec (d + 1) p - bin m e ∨
      bin m e - dec d p = dec (d + 1) p - bin m e ∧ d % 2 = 0) → Best m e lower p d := by
    refine fun h hn => ⟨h, fun c hc => ?_⟩
    rcases side c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨by unfold away; grind, fun he => .inl (same ?_)⟩
      unfold away at he; grind
    · have := hn (upper' h₁ hc)
      constructor <;> unfold away <;> grind
  have high : Back m e lower (d + 1) p → (Back m e lower d p → dec (d + 1) p - bin m e < bin m e - dec d p ∨
      bin m e - dec d p = dec (d + 1) p - bin m e ∧ (d + 1) % 2 = 0) → Best m e lower p (d + 1) := by
    refine fun h hn => ⟨h, fun c hc => ?_⟩
    rcases side c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := hn (lower' h₁ hc)
      constructor <;> unfold away <;> grind
    · refine ⟨by unfold away; grind, fun he => .inl (same ?_)⟩
      unfold away at he; grind
  by_cases hx : compareScaled d p m e = .eq
  · have h1 := back_exact (lower := lower) hm (compareScaled_eq.1 hx)
    have hv := compareScaled_eq.1 hx
    have : FloatDigits.pick m e lower d p = some d := by
      simp only [FloatDigits.pick, show FloatDigits.readsBack m e lower d p = true from h1, hx, decide_true,
        Bool.not_true, Bool.false_and]
    rw [this]
    refine ⟨fun c hc => ?_, nofun⟩
    cases hc
    exact ⟨.inl rfl, low h1 fun _ => .inl (by grind)⟩
  · cases h1 : FloatDigits.readsBack m e lower d p <;> cases h2 : FloatDigits.readsBack m e lower (d + 1) p <;>
      simp only [FloatDigits.pick, h1, h2, hx, decide_false, Bool.not_false, Bool.and_true, Bool.and_false,
        reduceCtorEq, false_implies, implies_true, Option.some.injEq, true_and, and_true]
    · intro _ c hc
      rcases side c with h | h
      · exact Bool.false_ne_true (h1.symm.trans (lower' h.1 hc))
      · exact Bool.false_ne_true (h2.symm.trans (upper' h.1 hc))
    · rintro c rfl
      exact ⟨.inr rfl, high h2 fun h => absurd (h1.symm.trans h) Bool.false_ne_true⟩
    · rintro c rfl
      exact ⟨.inl rfl, low h1 fun h => absurd (h2.symm.trans h) Bool.false_ne_true⟩
    · cases hc : compareScaled (2 * d + 1) p (2 * m) e with
      | gt =>
        have := compareScaled_gt.1 hc
        simp only [Option.some.injEq, reduceCtorEq, false_implies, and_true]
        rintro c rfl
        exact ⟨.inl rfl, low h1 fun _ => .inl (by grind)⟩
      | lt =>
        have := compareScaled_lt.1 hc
        simp only [Option.some.injEq, reduceCtorEq, false_implies, and_true]
        rintro c rfl
        exact ⟨.inr rfl, high h2 fun _ => .inl (by grind)⟩
      | eq =>
        have := compareScaled_eq.1 hc
        simp only [Option.some.injEq, reduceCtorEq, false_implies, and_true]
        rintro c rfl
        split
        · exact ⟨.inl rfl, low h1 fun _ => .inr ⟨by grind, by assumption⟩⟩
        · exact ⟨.inr rfl, high h2 fun _ => .inr ⟨by grind, by omega⟩⟩

/-! ## The float's own exponent -/

/-- The estimate of the exponent is within two of it, for every power of two that the finite
floats of `f32` and `f64` are between. -/
theorem estimate_near : ∀ i : Nat, i < 2300 → let l : Int := (i : Int) - 1150
    let est : Int := l * 30103 / 100000
    compareScaled 1 (est - 2) 1 l ≠ .gt ∧ compareScaled 1 (est + 2) 1 (l + 1) ≠ .lt := by
  decide +kernel

theorem one_dec (p : Int) : dec 1 p = 10 ^ p := by simp [dec]

theorem one_bin (e : Int) : bin 1 e = 2 ^ e := by simp [bin]

/-- **The exponent that printing starts from is the float's**: ten to it is the least power above
the float (numbers.float-digits). -/
theorem decimalExponent_spec (hm : 0 < m) (hl : -1150 ≤ (Nat.log2 m : Int) + e) (hu : (Nat.log2 m : Int) + e < 1150) :
    (10 : Rat) ^ (FloatDigits.decimalExponent m e - 1) ≤ bin m e ∧
      bin m e < 10 ^ FloatDigits.decimalExponent m e := by
  obtain ⟨h1, h2⟩ := estimate_near ((Nat.log2 m : Int) + e + 1150).toNat (by omega)
  rw [show ((((Nat.log2 m : Int) + e + 1150).toNat : Nat) : Int) - 1150 = (Nat.log2 m : Int) + e by omega] at h1 h2
  rw [Ne, compareScaled_gt, Rat.not_lt, one_dec, one_bin] at h1
  rw [Ne, compareScaled_lt, Rat.not_lt, one_dec, one_bin] at h2
  have hp := bin_pow_pos e
  have hlo : (2 : Rat) ^ ((Nat.log2 m : Int) + e) ≤ bin m e := by
    rw [Rat.zpow_add (by decide), Rat.zpow_natCast, bin]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt hp)
    have := Rat.natCast_le_natCast.2 (Nat.log2_self_le (n := m) (by omega))
    simpa using this
  have hhi : bin m e < (2 : Rat) ^ ((Nat.log2 m : Int) + e + 1) := by
    rw [show (Nat.log2 m : Int) + e + 1 = ((Nat.log2 m + 1 : Nat) : Int) + e by omega,
      Rat.zpow_add (by decide), Rat.zpow_natCast, bin]
    refine (Rat.mul_lt_mul_right hp).2 ?_
    have := Rat.natCast_lt_natCast.2 (Nat.lt_log2_self (n := m))
    simpa using this
  generalize hest : ((Nat.log2 m : Int) + e) * 30103 / 100000 = est at h1 h2
  have test : ∀ k : Int, compareScaled 1 k m e = .gt ↔ bin m e < 10 ^ k := fun k => by
    rw [compareScaled_gt, one_dec]
  have last : bin m e < (10 : Rat) ^ (est + 2) := by grind
  have first : (10 : Rat) ^ (est - 1 - 1) ≤ bin m e := by
    rw [show est - 1 - 1 = est - 2 by omega]; grind
  unfold FloatDigits.decimalExponent
  simp only [hest, List.find?_cons, test, List.find?_nil]
  by_cases c1 : bin m e < (10 : Rat) ^ (est - 1)
  · simpa [c1] using first
  · by_cases c2 : bin m e < (10 : Rat) ^ est
    · simpa [c1, c2] using Rat.not_lt.1 c1
    · by_cases c3 : bin m e < (10 : Rat) ^ (est + 1)
      · simpa [c1, c2, c3, show est + 1 - 1 = est by omega] using Rat.not_lt.1 c2
      · simpa [c1, c2, c3, last, show est + 2 - 1 = est + 1 by omega] using Rat.not_lt.1 c3

end Stilt.Coverage
