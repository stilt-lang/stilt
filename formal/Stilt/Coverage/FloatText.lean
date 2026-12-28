import Stilt.Coverage.FloatNotation

/-!
# What each float prints as

`text_reads_back` is the round trip of numbers.printing-floats over the bits of `f32` and `f64`:
every finite float but zero prints as a string of the grammar of numbers.parsing, whose decimal
rounds to that float, with a `-` exactly when its sign bit is set. The zeros print as `0.0` and
`-0.0`, and NaN and the infinities as strings that don't parse.

The model reads a string's decimal with Lean's own rounding, whose code Lean doesn't open to
proofs, so what is proved is the rounding that IEEE 754 defines, and not that Lean's is it.
-/

namespace Stilt.Coverage

theorem length_repr : ∀ (n d : Nat), 10 ^ n ≤ d → d < 10 ^ (n + 1) → d.repr.toList.length = n + 1 := by
  intro n
  simp only [Nat.toList_repr]
  induction n with
  | zero =>
    intro d _ h
    rw [Nat.toDigits_of_lt_base (by simpa using h)]
    rfl
  | succ n ih =>
    intro d h h'
    have h10 : 10 ≤ d := by
      have := Nat.one_le_pow n 10 (by decide)
      rw [Nat.pow_succ] at h
      omega
    rw [Nat.toDigits_of_base_le (by decide) h10, List.length_append, ih (d / 10)]
    · rfl
    · rw [Nat.pow_succ] at h; omega
    · rw [Nat.pow_succ] at h'; omega

section

variable (F : BinaryFormat) (b : Nat)

/-- The exponent field of the bits of a float. -/
def exponentField : Nat := b / 2 ^ F.bits % 2 ^ F.width

/-- The significand field. -/
def significandField : Nat := b % 2 ^ F.bits

/-- Whether the sign bit is set. -/
def signField : Bool := b / 2 ^ (F.bits + F.width) % 2 = 1

/-- The significand and the exponent of the float that bits stand for (numbers.ieee-754). -/
def floatOf : Nat × Int :=
  if exponentField F b = 0 then (significandField F b, F.minExp)
  else (significandField F b + 2 ^ F.bits, (exponentField F b : Int) + F.minExp - 1)

end

theorem finite_floatOf (F : BinaryFormat) (b : Nat) : Finite F (floatOf F b).1 (floatOf F b).2 := by
  have hs : significandField F b < 2 ^ F.bits := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold floatOf
  split
  · exact ⟨by rw [Nat.pow_succ]; omega, Int.le_refl _, .inr rfl⟩
  · exact ⟨by rw [Nat.pow_succ]; show _ + _ < _; omega, by show _ ≤ _ + _ - _; omega, .inl (Nat.le_add_left _ _)⟩

/-- The rounding interval's lower half is half as wide for the floats that the model says. -/
def lowerOf (F : BinaryFormat) (b : Nat) : Bool :=
  if exponentField F b = 0 then false else decide (significandField F b = 0 ∧ exponentField F b > 1)

theorem lowerOf_eq (F : BinaryFormat) (b : Nat) :
    decide ((floatOf F b).1 = 2 ^ F.bits ∧ F.minExp < (floatOf F b).2) = lowerOf F b := by
  have hlt : significandField F b < 2 ^ F.bits := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold floatOf lowerOf
  generalize 2 ^ F.bits = B at *
  by_cases h : exponentField F b = 0
  · simp only [h, ↓reduceIte]
    exact decide_eq_false fun h => by omega
  · simp only [h, ↓reduceIte]
    refine decide_eq_decide.2 ?_
    omega

/-- The text of a finite float but zero: its sign, and the notation of its digits. -/
theorem text_eq {F : BinaryFormat} {b : Nat} (hfin : exponentField F b ≠ F.top)
    (hz : ¬ (exponentField F b = 0 ∧ significandField F b = 0)) :
    (F.text b).toList = (if signField F b then ['-'] else []) ++
      (floatNotation (F.shortest (floatOf F b).1 (floatOf F b).2 (lowerOf F b)).1
        (F.shortest (floatOf F b).1 (floatOf F b).2 (lowerOf F b)).2).toList := by
  unfold BinaryFormat.text
  simp only [show b / 2 ^ F.bits % 2 ^ F.width = exponentField F b from rfl,
    show b % 2 ^ F.bits = significandField F b from rfl, hfin, hz, ↓reduceIte]
  have hsign : (if b / 2 ^ (F.bits + F.width) % 2 = 1 then "-" else "").toList =
      if signField F b then ['-'] else [] := by
    by_cases h : b / 2 ^ (F.bits + F.width) % 2 = 1 <;> simp [signField, h]
  rw [String.toList_append, hsign]
  unfold floatOf lowerOf
  by_cases h : exponentField F b = 0 <;> simp only [h, ↓reduceIte]

/-- **A finite float that isn't zero prints as a string that parses, as a decimal that rounds to
the float, with a `-` when its sign bit is set** (numbers.printing-floats, numbers.parsing). -/
theorem text_reads_back (t : FloatTy) (b : Nat) (hfin : exponentField t.format b ≠ t.format.top)
    (hz : ¬ (exponentField t.format b = 0 ∧ significandField t.format b = 0)) :
    ∃ c q, FloatForm (t.format.text b).toList (signField t.format b) c q ∧
      Nearest t.format (dec c q) (floatOf t.format b).1 (floatOf t.format b).2 := by
  have hF := finite_floatOf t.format b
  have hconst : 4 ≤ t.format.bits ∧ t.format.minExp ≤ -5 ∧ -1074 ≤ t.format.minExp ∧ t.format.bits ≤ 52 ∧
      (t.format.top : Int) + t.format.minExp ≤ 973 ∧ 0 < t.format.width := by cases t <;> decide
  have htop : exponentField t.format b < t.format.top := by
    have : exponentField t.format b < 2 ^ t.format.width := Nat.mod_lt _ (Nat.pow_pos (by decide))
    unfold BinaryFormat.top at *
    omega
  generalize hfm : t.format = F at *
  have hm : 0 < (floatOf F b).1 := by
    unfold floatOf
    split
    · show 0 < significandField F b; omega
    · exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)
  have hlog : (Nat.log2 (floatOf F b).1) ≤ F.bits := by
    have := (Nat.log2_lt (by omega)).2 hF.fits
    omega
  have he : (floatOf F b).2 ≤ 971 := by
    unfold floatOf
    split
    · show F.minExp ≤ 971; omega
    · show (exponentField F b : Int) + F.minExp - 1 ≤ 971; omega
  obtain ⟨n, hs⟩ := shortest_spec hconst.1 hconst.2.1 hF hm (by have := hF.least; omega) (by omega)
  rw [lowerOf_eq] at hs
  have htext := text_eq hfin hz
  generalize F.shortest _ _ _ = r at *
  obtain ⟨h0, h1, h2⟩ := hs.digits
  have hlen := length_repr (n - 1) r.1 h1 (by rwa [show n - 1 + 1 = n by omega])
  obtain ⟨c, q, hform, hv⟩ := notation_form (n := n) r.2 (signField F b)
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h1) (by omega)
  exact ⟨c, q, htext ▸ hform, by rw [hv]; exact hs.back⟩

/-- The zeros print as `0.0` and `-0.0`, NaN of either sign and of any payload as `nan`, and the
infinities as `inf` and `-inf` (numbers.printing-floats). -/
theorem text_special (F : BinaryFormat) (b : Nat) (hw : 0 < F.width) :
    (exponentField F b = 0 ∧ significandField F b = 0 →
      F.text b = if signField F b then "-0.0" else "0.0") ∧
    (exponentField F b = F.top ∧ significandField F b ≠ 0 → F.text b = "nan") ∧
    (exponentField F b = F.top ∧ significandField F b = 0 → F.text b = if signField F b then "-inf" else "inf") := by
  have htop : (0 : Nat) ≠ F.top := by
    have : 2 ^ 1 ≤ 2 ^ F.width := Nat.pow_le_pow_right (by decide) hw
    unfold BinaryFormat.top
    omega
  unfold BinaryFormat.text signField
  simp only [show b / 2 ^ F.bits % 2 ^ F.width = exponentField F b from rfl,
    show b % 2 ^ F.bits = significandField F b from rfl]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
  · simp only [h, h', htop, ↓reduceIte, and_self, decide_eq_true_eq]
    split <;> rfl
  · simp only [h, h', ↓reduceIte]
  · simp only [h, h', ↓reduceIte, decide_eq_true_eq]
    split <;> rfl

/-- The table of numbers.float-notation, from the bits of each `f64`, and the tie of
numbers.float-digits. -/
example : FloatTy.f64.format.text 0x3FF0000000000000 = "1.0" ∧ FloatTy.f64.format.text 0x3FB999999999999A = "0.1" ∧
    FloatTy.f64.format.text 0x40FE240C9FBE76C9 = "123456.789" ∧ FloatTy.f64.format.text 0x3F1A36E2EB1C432D = "0.0001" ∧
    FloatTy.f64.format.text 0x3EE4F8B588E368F1 = "1e-5" ∧ FloatTy.f64.format.text 0x3E8421F5F40D8376 = "1.5e-7" ∧
    FloatTy.f64.format.text 0x4341C37937E08000 = "1e16" ∧
    FloatTy.f64.format.text 0x4311E52F96E3BB71 = "1259266790452956.2" := by
  decide +kernel

end Stilt.Coverage
