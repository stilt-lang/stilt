import Stilt.Library.Json.Decimals
import Stilt.Library.Json.RoundTrip

/-!
# Floats in JSON

`float` of `Stilt.Library.Json.Shapes` takes the text of a float and the reading of one. Here they
are those of `f32` and `f64`, over their bits: a float writes the text that
numbers.printing-floats gives it, and reads a number as its own value rounded once to the type
(std.json-reading). `floats_return` proves that every finite float comes back with its bits, its
sign among them, and `rounded_twice` that an `f32` read through an `f64` doesn't always.
-/

namespace Stilt.Library.Json

open Coverage (FloatForm Finite Nearest dec bin exponentField significandField signField floatOf)

/-- The bits of an infinity, without its sign. -/
def infinity (F : BinaryFormat) : Nat := F.top * 2 ^ F.bits

/-- A sign's bit. -/
def signBit (F : BinaryFormat) (neg : Bool) : Nat := if neg then 2 ^ (F.bits + F.width) else 0

/-- `read_float`: the float that a number's text writes. Any number is refused that `str.to_f64` has
no value for, and an `f32` past the largest finite one is an infinity. -/
def readFloat (t : FloatTy) (w : List Nat) : Option Nat :=
  match decimalOf (asChars w) with
  | none => none
  | some (neg, c, q) =>
    if infinity FloatTy.f64.format ≤ magnitude FloatTy.f64.format c q then none
    else some (signBit t.format neg + min (magnitude t.format c q) (infinity t.format))

/-- The text of a finite float, and as an error that of a NaN or an infinity. -/
def floatText (t : FloatTy) (b : Nat) : Except String (List Nat) :=
  if exponentField t.format b = t.format.top then .error (t.format.text b)
  else .ok (asBytes (t.format.text b).toList)

/-- The JSON of `f32` and `f64`, over their bits. -/
def floatJson (t : FloatTy) (name : String) : Json Nat := float name (floatText t) (readFloat t)

/-! ## What is read -/

/-- **`r` is `c × 10^q` rounded to the format**: the bits of the nearest finite float, or of an
infinity when the nearest is past the largest (numbers.ieee-754). -/
def Rounded (F : BinaryFormat) (c : Nat) (q : Int) (r : Nat) : Prop :=
  ∃ m e, Finite F m e ∧ Nearest F (dec c q) m e ∧ r = min (pack F m e) (infinity F)

theorem format_facts (t : FloatTy) : 1 ≤ t.format.bits ∧ t.format.minExp ≤ 0 := by
  cases t <;> decide

theorem rounded_iff (t : FloatTy) {c : Nat} {q : Int} {r : Nat} : Rounded t.format c q r ↔
    r = min (magnitude t.format c q) (infinity t.format) := by
  obtain ⟨m, e, hf, hn, hm⟩ := magnitude_nearest (format_facts t).1 (format_facts t).2 c q
  constructor
  · rintro ⟨m', e', hf', hn', rfl⟩
    obtain ⟨rfl, rfl⟩ := Nearest.unique hf hf' hn hn'
    rw [hm]
  · rintro rfl
    exact ⟨m, e, hf, hn, by rw [hm]⟩

/-- **A float reads from a number that `str.to_f64` has a value for, as that number rounded once to
the type, and from no other JSON** (std.json-reading). -/
theorem float_reads {t : FloatTy} {name : String} {path : List Nat} {v : Value} {b : Nat} :
    (floatJson t name).read path v = .ok b ↔ ∃ w neg c q r, v = .number w ∧
      FloatForm (asChars w) neg c q ∧
      ¬ Rounded FloatTy.f64.format c q (infinity FloatTy.f64.format) ∧
      Rounded t.format c q r ∧ b = signBit t.format neg + r := by
  cases v with
  | number w =>
    have hr : ∀ b, readFloat t w = some b ↔ ∃ neg c q, FloatForm (asChars w) neg c q ∧
        ¬ infinity FloatTy.f64.format ≤ magnitude FloatTy.f64.format c q ∧
        b = signBit t.format neg + min (magnitude t.format c q) (infinity t.format) := by
      intro b
      unfold readFloat
      constructor
      · intro h
        split at h
        · cases h
        rename_i neg c q hd
        split at h
        · cases h
        rename_i hle
        cases h
        exact ⟨neg, c, q, decimalOf_iff.1 hd, hle, rfl⟩
      · rintro ⟨neg, c, q, hf, hle, rfl⟩
        rw [decimalOf_iff.2 hf]
        exact ite_eq_right hle
    have h64 : ∀ c q, Rounded FloatTy.f64.format c q (infinity FloatTy.f64.format) ↔
        infinity FloatTy.f64.format ≤ magnitude FloatTy.f64.format c q := fun c q => by
      rw [rounded_iff]; omega
    have hread : (floatJson t name).read path (.number w) = .ok b ↔ readFloat t w = some b := by
      simp only [floatJson, float]
      cases readFloat t w with
      | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      | some x => simp
    rw [hread, hr]
    constructor
    · rintro ⟨neg, c, q, hf, hle, rfl⟩
      exact ⟨w, neg, c, q, _, rfl, hf, by rwa [h64], (rounded_iff t).2 rfl, rfl⟩
    · rintro ⟨w', neg, c, q, r, hw, hf, hle, hround, rfl⟩
      cases hw
      rw [h64] at hle
      exact ⟨neg, c, q, hf, hle, by rw [(rounded_iff t).1 hround]⟩
  | _ => exact ⟨fun h => (nomatch h), fun ⟨_, _, _, _, _, h, _⟩ => (nomatch h)⟩

/-! ## The round trip -/

/-- The bits of a float are its sign's and those of its significand and exponent. -/
theorem bits_split (F : BinaryFormat) {b : Nat} (hb : b < 2 ^ (F.bits + F.width + 1)) :
    b = signBit F (signField F b) + pack F (floatOf F b).1 (floatOf F b).2 := by
  have h₁ := Nat.div_add_mod b (2 ^ (F.bits + F.width))
  have h₂ : b / 2 ^ (F.bits + F.width) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_succ']; exact hb
  have h₃ : b % 2 ^ (F.bits + F.width) =
      significandField F b + 2 ^ F.bits * exponentField F b := by
    rw [Nat.pow_add]; exact Nat.mod_mul
  have h₄ : pack F (floatOf F b).1 (floatOf F b).2 =
      significandField F b + 2 ^ F.bits * exponentField F b := by
    unfold pack floatOf
    split
    · rename_i h; simp [h]
    · rename_i h
      obtain ⟨n, hn⟩ : ∃ n, exponentField F b = n + 1 := ⟨exponentField F b - 1, by omega⟩
      simp only [hn]
      rw [show (((n + 1 : Nat) : Int) + F.minExp - 1 - F.minExp).toNat = n by omega, Nat.mul_add,
        Nat.mul_comm n]
      omega
  rw [h₄, ← h₃]
  unfold signBit signField
  generalize b / 2 ^ (F.bits + F.width) = s at *
  generalize b % 2 ^ (F.bits + F.width) = r at *
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · simpa using h₁.symm
  · simpa using h₁.symm

/-- A finite float is below an infinity. -/
theorem pack_lt (F : BinaryFormat) {b : Nat} (hfin : exponentField F b ≠ F.top) :
    pack F (floatOf F b).1 (floatOf F b).2 < infinity F := by
  have hs : significandField F b < 2 ^ F.bits := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have he : exponentField F b < 2 ^ F.width := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ht : exponentField F b + 1 ≤ F.top := by unfold BinaryFormat.top at *; omega
  have := Nat.mul_le_mul_right (2 ^ F.bits) ht
  rw [Nat.add_mul] at this
  unfold pack infinity floatOf
  split
  · rename_i h; rw [h] at this; simp at this ⊢; omega
  · rename_i h
    obtain ⟨n, hn⟩ : ∃ n, exponentField F b = n + 1 := ⟨exponentField F b - 1, by omega⟩
    rw [hn, Nat.add_mul] at this
    simp only [hn]
    rw [show (((n + 1 : Nat) : Int) + F.minExp - 1 - F.minExp).toNat = n by omega]
    omega

/-- A decimal that an `f64` can't hold is 2^1023 or more. -/
theorem overflow_large {F : BinaryFormat} (hmin : F.minExp ≤ 0) (ht : 3 ≤ F.top) {c : Nat} {q : Int}
    (h : infinity F ≤ magnitude F c q) :
    ((2 : Rat)) ^ (F.minExp + (F.bits + (F.top - 2) : Nat)) ≤ dec c q := by
  obtain ⟨⟨N, D⟩, hu⟩ : ∃ p, inUnits F c q = p := ⟨_, rfl⟩
  have hD := units_pos hu
  unfold magnitude infinity at h
  rw [hu] at h
  dsimp only at h
  obtain ⟨s, hs⟩ : ∃ s, s = place F N D := ⟨_, rfl⟩
  rw [← hs] at h
  obtain ⟨hlt, _⟩ := quotient_bounds hs
  have hle : quotient N D s ≤ 2 * 2 ^ F.bits := by
    rw [Nat.pow_succ] at hlt
    unfold quotient; split <;> omega
  have hst : F.top ≤ s + 2 := by
    refine Nat.le_of_mul_le_mul_right (Nat.le_trans h ?_)
      (Nat.pow_pos (n := F.bits) (by decide : 0 < 2))
    rw [Nat.add_mul]; omega
  have hN : 2 ^ (F.bits + (F.top - 2)) * D ≤ N := by
    have ht0 : N / D ≠ 0 := by
      intro h0; unfold place at hs; rw [h0] at hs; simp at hs; omega
    have h₁ := Nat.log2_self_le ht0
    have h₂ : 2 ^ (F.bits + (F.top - 2)) ≤ N / D :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold place at hs; omega)) h₁
    exact (Nat.le_div_iff_mul_le hD).1 h₂
  have hc := (units_compare hmin hu (4 * 2 ^ (F.bits + (F.top - 2))) 0).1
  have hv : bin (4 * 2 ^ (F.bits + (F.top - 2))) (F.minExp + (0 : Nat) - 2) =
      (2 : Rat) ^ (F.minExp + (F.bits + (F.top - 2) : Nat)) := by
    have h4 : (2 : Rat) ^ F.minExp = 4 * 2 ^ (F.minExp - 2) := by
      rw [show F.minExp = F.minExp - 2 + 1 + 1 by omega, Rat.zpow_add_one (by decide),
        Rat.zpow_add_one (by decide), show F.minExp - 2 + 1 + 1 - 2 = F.minExp - 2 by omega]
      grind
    rw [Rat.zpow_add (by decide), Rat.zpow_natCast, h4, bin, Rat.natCast_mul, Rat.natCast_pow,
      show F.minExp + (0 : Nat) - 2 = F.minExp - 2 by omega]
    rw [show ((4 : Nat) : Rat) = 4 from rfl, show ((2 : Nat) : Rat) = 2 from rfl]
    grind
  rw [← hv]
  refine Rat.not_lt.1 (mt hc.1 ?_)
  rw [Nat.pow_zero, Nat.mul_one, Nat.mul_assoc]
  omega

/-- A decimal that rounds to a finite float of either type is one that an `f64` holds. -/
theorem holds_f64 {t : FloatTy} {b c : Nat} {q : Int}
    (hfin : exponentField t.format b ≠ t.format.top)
    (hn : Nearest t.format (dec c q) (floatOf t.format b).1 (floatOf t.format b).2) :
    ¬ infinity FloatTy.f64.format ≤ magnitude FloatTy.f64.format c q := by
  have hf := Coverage.finite_floatOf t.format b
  cases t with
  | f64 =>
    obtain ⟨m, e, hf', hn', hm⟩ :=
      magnitude_nearest (F := FloatTy.f64.format) (by decide) (by decide) c q
    obtain ⟨h₁, h₂⟩ := Nearest.unique hf hf' hn hn'
    rw [hm, ← h₁, ← h₂]
    exact Nat.not_le.2 (pack_lt _ hfin)
  | f32 =>
    intro h
    have hlarge := overflow_large (by decide) (by decide) h
    -- The decimal is no further than the float above.
    obtain ⟨m₁, e₁, h₁, hv⟩ := Coverage.exists_above hf
    have hc := (hn m₁ e₁ h₁).1
    have hp := Coverage.bin_pow_pos (floatOf FloatTy.f32.format b).2
    have hle : dec c q ≤ bin (floatOf FloatTy.f32.format b).1 (floatOf FloatTy.f32.format b).2 +
        2 ^ (floatOf FloatTy.f32.format b).2 := by
      rw [hv] at hc; unfold Coverage.away at hc; grind
    have he : (floatOf FloatTy.f32.format b).2 ≤ 104 := by
      have : exponentField FloatTy.f32.format b < 2 ^ FloatTy.f32.format.width :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hw : FloatTy.f32.format.width = 8 := rfl
      have hm : FloatTy.f32.format.minExp = -149 := by decide
      have htop : FloatTy.f32.format.top = 255 := by decide
      rw [hw] at this; rw [htop] at hfin
      unfold floatOf
      split
      · show FloatTy.f32.format.minExp ≤ 104; omega
      · show (exponentField FloatTy.f32.format b : Int) + FloatTy.f32.format.minExp - 1 ≤ 104; omega
    have hm := hf.fits
    generalize (floatOf FloatTy.f32.format b).1 = m at *
    generalize (floatOf FloatTy.f32.format b).2 = e at *
    have hm : ((m + 1 : Nat) : Rat) ≤ ((2 ^ 24 : Nat) : Rat) := Rat.natCast_le_natCast.2 hm
    have h₂ := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hp)
    have h₃ : (2 : Rat) ^ e ≤ 2 ^ (104 : Int) := by
      have := Coverage.pow_split (b := 2) (by decide) he
      rw [show ((2 : Nat) : Rat) = 2 from rfl] at this
      have hone : ((1 : Nat) : Rat) ≤ ((2 ^ (104 - e).toNat : Nat) : Rat) :=
        Rat.natCast_le_natCast.2 Nat.one_le_two_pow
      have := Rat.mul_le_mul_of_nonneg_left hone (Rat.le_of_lt hp)
      rw [show ((1 : Nat) : Rat) = 1 from rfl] at this
      grind
    have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.natCast_nonneg (a := 2 ^ 24))
    have h₅ : ((2 ^ 24 : Nat) : Rat) * 2 ^ (104 : Int) <
        2 ^ (FloatTy.f64.format.minExp +
          (FloatTy.f64.format.bits + (FloatTy.f64.format.top - 2) : Nat)) := by
      decide +kernel
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h₂
    simp only [bin] at hle
    grind

/-- What a finite float prints as is of the grammar of floats, as a decimal nearest to it, with its
sign. -/
theorem text_form (t : FloatTy) {b : Nat} (hfin : exponentField t.format b ≠ t.format.top) :
    ∃ c q, FloatForm (t.format.text b).toList (signField t.format b) c q ∧
      Nearest t.format (dec c q) (floatOf t.format b).1 (floatOf t.format b).2 := by
  by_cases hz : exponentField t.format b = 0 ∧ significandField t.format b = 0
  · have ht := (Coverage.text_special t.format b (by cases t <;> decide)).1 hz
    refine ⟨0, -1, ?_, ?_⟩
    · rw [ht]
      cases signField t.format b
      · exact FloatForm.mk (neg := false) (whole := ['0']) (exp := []) ⟨by decide, by decide⟩
          (.digits (ds := ['0']) ⟨by decide, by decide⟩) .none
      · exact FloatForm.mk (neg := true) (whole := ['0']) (exp := []) ⟨by decide, by decide⟩
          (.digits (ds := ['0']) ⟨by decide, by decide⟩) .none
    · have : floatOf t.format b = (0, t.format.minExp) := by
        unfold floatOf; rw [ite_eq_left hz.1, hz.2]
      rw [this]
      refine nearest_zero ?_
      have := Coverage.bin_pow_pos (t.format.minExp - 2)
      have h2 : bin 2 (t.format.minExp - 2) = 2 * 2 ^ (t.format.minExp - 2) := rfl
      rw [h2, show dec 0 (-1) = 0 by simp [dec]]
      grind
  · exact Coverage.text_reads_back t b hfin hz

/-- **Every finite `f32` and `f64` reads back from its text with the same bits**
(std.json-reading, numbers.printing-floats): `-0.0` keeps its sign. -/
theorem readFloat_text (t : FloatTy) {b : Nat} (hb : b < 2 ^ (t.format.bits + t.format.width + 1))
    (hfin : exponentField t.format b ≠ t.format.top) :
    readFloat t (asBytes (t.format.text b).toList) = some b := by
  obtain ⟨c, q, hform, hn⟩ := text_form t hfin
  obtain ⟨m, e, hf, hn', hm⟩ := magnitude_nearest (format_facts t).1 (format_facts t).2 c q
  obtain ⟨h₁, h₂⟩ := Nearest.unique (Coverage.finite_floatOf t.format b) hf hn hn'
  have hlt := pack_lt t.format hfin
  unfold readFloat
  rw [asChars_asBytes, decimalOf_iff.2 hform]
  dsimp only
  rw [ite_eq_right (holds_f64 hfin hn), hm, ← h₁, ← h₂, Nat.min_eq_left (Nat.le_of_lt hlt),
    ← bits_split t.format hb]

/-- **`from_value(to_value(x))` is `x` for every `f32` and `f64` that is written**
(std.json-reading). -/
theorem floats_return (t : FloatTy) (name : String) {b : Nat}
    (hb : b < 2 ^ (t.format.bits + t.format.width + 1)) : Returns (floatJson t name) b := by
  refine float_returns fun w hw => ?_
  unfold floatText at hw
  split at hw
  · cases hw
  · rename_i hfin
    cases hw
    exact readFloat_text t hb hfin

/-! ## What is written -/

/-- The digits of a number other than 0, in either notation, don't start with a 0 before another
digit. -/
theorem notation_head {d : Nat} (hd : 0 < d) (k : Int) (r : List Char)
    (h : (floatNotation d k).toList = '0' :: r) : ∀ c ∈ r.head?, c.isDigit = false := by
  obtain ⟨z, hz⟩ := Coverage.strip_zeros d.repr.toList
  obtain ⟨_, hdig, hv⟩ := Coverage.digits_repr d
  unfold floatNotation at h
  simp only [String.toList_ofList] at h
  rw [show toString d = d.repr from rfl] at h
  generalize (d.repr.toList.reverse.dropWhile (· = '0')).reverse = ds at *
  cases ds with
  | nil =>
    rw [List.nil_append] at hz
    rw [hz, Coverage.digitsOf_zeros] at hv; omega
  | cons a ds =>
    have ha : a ≠ '0' := by
      rintro rfl
      have := Coverage.shown_canonical d (by rw [hz]; rfl)
      omega
    split at h
    · rename_i hfix
      split at h
      · cases h; intro c hc; cases hc; decide
      · rename_i hk
        split at h
        · simp at h; exact absurd h.1 ha
        · obtain ⟨n, hn⟩ : ∃ n, k.toNat = n + 1 := ⟨k.toNat - 1, by omega⟩
          rw [hn] at h; simp at h; exact absurd h.1 ha
    · simp at h; exact absurd h.1 ha

/-- The digits of a float but zero aren't 0. -/
theorem shortest_pos (t : FloatTy) {b : Nat} (hfin : exponentField t.format b ≠ t.format.top)
    (hz : ¬ (exponentField t.format b = 0 ∧ significandField t.format b = 0)) :
    0 < (t.format.shortest (floatOf t.format b).1 (floatOf t.format b).2
      (Coverage.lowerOf t.format b)).1 := by
  have hF := Coverage.finite_floatOf t.format b
  have hc : 4 ≤ t.format.bits ∧ t.format.minExp ≤ -5 ∧ -1074 ≤ t.format.minExp ∧
      t.format.bits ≤ 52 ∧ (t.format.top : Int) + t.format.minExp ≤ 973 := by cases t <;> decide
  have htop : exponentField t.format b < 2 ^ t.format.width :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hm : 0 < (floatOf t.format b).1 := by
    unfold floatOf
    split
    · show 0 < significandField t.format b; omega
    · exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)
  have hlog : Nat.log2 (floatOf t.format b).1 ≤ t.format.bits := by
    have := (Nat.log2_lt (by omega)).2 hF.fits
    omega
  have he : (floatOf t.format b).2 ≤ 971 := by
    unfold BinaryFormat.top at *
    unfold floatOf
    split
    · show t.format.minExp ≤ 971; omega
    · show (exponentField t.format b : Int) + t.format.minExp - 1 ≤ 971; omega
  obtain ⟨n, hs⟩ := Coverage.shortest_spec hc.1 hc.2.1 hF hm (by have := hF.least; omega) (by omega)
  rw [Coverage.lowerOf_eq] at hs
  exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hs.digits.2.1

/-- **JSON has a number for every finite float**: what one prints as is of JSON's grammar, and not
only of the wider one that `str.to_f64` reads (std.json-writing). -/
theorem text_number (t : FloatTy) {b : Nat} (hfin : exponentField t.format b ≠ t.format.top) :
    Number (asBytes (t.format.text b).toList) := by
  obtain ⟨c, q, hform, _⟩ := text_form t hfin
  by_cases hz : exponentField t.format b = 0 ∧ significandField t.format b = 0
  · have ht := (Coverage.text_special t.format b (by cases t <;> decide)).1 hz
    rw [ht] at hform ⊢
    cases hs : signField t.format b
    · rw [hs] at hform
      exact form_number (neg := false) (cs := ['0', '.', '0']) hform (by
        intro r h c hc; cases h; cases hc; decide)
    · rw [hs] at hform
      exact form_number (neg := true) (cs := ['0', '.', '0']) hform (by
        intro r h c hc; cases h; cases hc; decide)
  · have ht := Coverage.text_eq hfin hz
    rw [ht] at hform ⊢
    exact form_number hform fun r h => notation_head (shortest_pos t hfin hz) _ r h

/-- What is written for a float is one of JSON's numbers, and what JSON has no number for panics. -/
theorem floats_write (t : FloatTy) (name : String) (path : List Nat) (b : Nat) :
    (∃ w, (floatJson t name).write path b = .ok (.number w) ∧ Number w ∧
        w = asBytes (t.format.text b).toList) ∨
      exponentField t.format b = t.format.top ∧
        ∃ m, (floatJson t name).write path b = .error (.explicit m) := by
  by_cases h : exponentField t.format b = t.format.top
  · refine .inr ⟨h, ?_⟩
    simp only [floatJson, float, floatText, ite_eq_left h]
    exact ⟨_, rfl⟩
  · refine .inl ⟨_, ?_, text_number t h, rfl⟩
    simp only [floatJson, float, floatText, ite_eq_right h]

/-! ## Examples -/

/-- `float.to_text` of a value of the bits `b`, as text. -/
def shown (t : FloatTy) (b : Nat) : Except String String :=
  (floatText t b).map fun w => String.ofList (asChars w)

def bytes (s : String) : List Nat := asBytes s.toList

/-- 0.1 as an `f64` and as an `f32`, both signs of zero, the least `f32` and the largest. -/
example : shown .f64 0x3FB999999999999A = .ok "0.1" ∧ shown .f32 0x3DCCCCCD = .ok "0.1" ∧
    shown .f32 0x80000000 = .ok "-0.0" ∧ shown .f32 1 = .ok "1e-45" ∧
    shown .f32 0x7F7FFFFF = .ok "3.4028235e38" ∧ shown .f32 0x7F800000 = .error "inf" := by
  decide +kernel

example : readFloat .f64 (bytes "0.1") = some 0x3FB999999999999A ∧
    readFloat .f32 (bytes "0.1") = some 0x3DCCCCCD ∧ readFloat .f32 (bytes "-0") = some 0x80000000 ∧
    readFloat .f64 (bytes "1E+2") = some 0x4059000000000000 := by
  decide +kernel

/-- Past the largest `f32`, a number reads as an infinity. Past the largest `f64`, it is refused, at
both types. -/
example : readFloat .f32 (bytes "1e39") = some 0x7F800000 ∧
    readFloat .f32 (bytes "-1e39") = some 0xFF800000 ∧
    readFloat .f64 (bytes "1e309") = none ∧ readFloat .f32 (bytes "1e309") = none := by
  decide +kernel

/-- The `f32` nearest a finite `f64`, from the exact value of the `f64`. -/
def narrowed (b : Nat) : Nat :=
  let (m, e) := floatOf FloatTy.f64.format b
  magnitude FloatTy.f32.format (m * 2 ^ e.toNat * 5 ^ (-e).toNat) (min e 0)

/-- What `narrowed` rounds is the value of the `f64`. -/
theorem narrowed_exact (m : Nat) (e : Int) :
    dec (m * 2 ^ e.toNat * 5 ^ (-e).toNat) (min e 0) = bin m e := by
  have h2 := Coverage.pow_toNat (b := 2) (by decide) e
  have h10 := Coverage.pow_toNat (b := 10) (by decide) (min e 0)
  rw [show (min e 0).toNat = 0 by omega, show (-(min e 0)).toNat = (-e).toNat by omega] at h10
  have split : ((10 ^ (-e).toNat : Nat) : Rat) =
      (2 ^ (-e).toNat : Nat) * (5 ^ (-e).toNat : Nat) := by
    rw [← Rat.natCast_mul, ← Nat.mul_pow]
  have h5 : (0 : Rat) < 2 ^ (-e).toNat := Rat.pow_pos (by decide)
  simp only [dec, bin, Rat.natCast_mul, Rat.natCast_pow] at *
  rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((2 : Nat) : Rat) = 2 from rfl,
    show ((5 : Nat) : Rat) = 5 from rfl] at split
  rw [show ((2 : Nat) : Rat) = 2 from rfl, show ((5 : Nat) : Rat) = 5 from rfl]
  rw [split] at h10
  generalize (2 : Rat) ^ (-e).toNat = a at *
  generalize (5 : Rat) ^ (-e).toNat = b at *
  generalize (10 : Rat) ^ min e 0 = d at *
  generalize (2 : Rat) ^ e.toNat = g at *
  generalize (2 : Rat) ^ e = f at *
  subst h2
  have : d * (a * b) = 1 := by rw [h10]; rfl
  grind

/-- **An `f32` that is rounded to an `f64` first can be another one**: `7.038531e-26` is the text of
the `f32` whose bits are `0x15AE43FD`, and the `f64` nearest that number is halfway between it and
the next, whose significand is even. So `readFloat` rounds once. -/
theorem rounded_twice : shown .f32 0x15AE43FD = .ok "7.038531e-26" ∧
    readFloat .f32 (bytes "7.038531e-26") = some 0x15AE43FD ∧
    (readFloat .f64 (bytes "7.038531e-26")).map narrowed = some 0x15AE43FE := by
  decide +kernel

end Stilt.Library.Json
