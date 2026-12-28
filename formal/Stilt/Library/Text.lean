import Stilt.Library.Base

/-!
# Digits

A `str` is here the list of its characters. `digits n` is what `{n}` writes for a natural
number, and `padStart` and `stripZeros` are the source's `pad_start(width, "0")` and its loop
of `strip_suffix("0")`. `read` gives the number that digits write.
-/

namespace Stilt.Library.Text

/-- `"{n}"` of a number from 0 up. -/
def digits (n : Nat) : List Char := Nat.toDigits 10 n

/-- `text.pad_start(width, "0")`. -/
def padStart (width : Nat) (text : List Char) : List Char :=
  List.replicate (width - text.length) '0' ++ text

/-- A `loop` that takes `c` off the end of `text` with `strip_suffix` until it isn't there. A
text of `n` characters ends it within `n` turns. -/
def stripTurns (c : Char) : Nat → List Char → List Char
  | 0, text => text
  | n + 1, text => if text.getLast? = some c then stripTurns c n text.dropLast else text

def stripEnd (c : Char) (text : List Char) : List Char := stripTurns c text.length text

/-- The loop of `decimal`, which takes the `0`s off the end. -/
def stripZeros (text : List Char) : List Char := stripEnd '0' text

/-- The number that the digits of `text` write. -/
def read (text : List Char) : Nat := Nat.ofDigitChars 10 text 0

theorem read_digits (n : Nat) : read (digits n) = n := Nat.ofDigitChars_ten_toDigits

theorem read_append (a b : List Char) : read (a ++ b) = 10 ^ b.length * read a + read b := by
  rw [read, Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero]; rfl

theorem read_zeros (n : Nat) : read (List.replicate n '0') = 0 := by
  rw [read, Nat.ofDigitChars_replicate_zero]; simp

theorem read_padStart (width : Nat) (text : List Char) : read (padStart width text) = read text := by
  rw [padStart, read_append, read_zeros]; simp

theorem length_padStart {width : Nat} {text : List Char} (h : text.length ≤ width) :
    (padStart width text).length = width := by
  simp only [padStart, List.length_append, List.length_replicate]; omega

theorem length_digits {n width : Nat} (h : n < 10 ^ width) (hw : 0 < width) :
    (digits n).length ≤ width := (Nat.length_toDigits_le_iff (by decide) hw).2 h

theorem isDigit_digits {n : Nat} {c : Char} (h : c ∈ digits n) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem isDigit_padStart {width : Nat} {text : List Char} (h : ∀ c ∈ text, c.isDigit = true)
    {c : Char} (hc : c ∈ padStart width text) : c.isDigit = true := by
  rcases List.mem_append.1 hc with hc | hc
  · rw [List.eq_of_mem_replicate hc]; decide
  · exact h c hc

/-- What the loop leaves doesn't end with `c`, and it takes off nothing but `c`s. -/
theorem stripEnd_spec (c : Char) (text : List Char) :
    (∃ k, text = stripEnd c text ++ List.replicate k c) ∧ (stripEnd c text).getLast? ≠ some c := by
  have loop : ∀ (n : Nat) (text : List Char), text.length ≤ n →
      (∃ k, text = stripTurns c n text ++ List.replicate k c) ∧
        (stripTurns c n text).getLast? ≠ some c := by
    intro n
    induction n with
    | zero =>
      intro text h
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
      exact ⟨⟨0, rfl⟩, by simp [stripTurns]⟩
    | succ n ih =>
      intro text h
      unfold stripTurns
      split
      · rename_i hl
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
        rw [List.dropLast_concat]
        obtain ⟨⟨k, hk⟩, h2⟩ := ih ys (by rw [List.length_append] at h; simp at h; omega)
        refine ⟨⟨k + 1, ?_⟩, h2⟩
        rw [List.replicate_succ', ← List.append_assoc, ← hk]
      · rename_i hl; exact ⟨⟨0, by simp⟩, hl⟩
  exact loop _ text (Nat.le_refl _)

/-- Text is its part without the zeros at its end, then those zeros. -/
theorem stripZeros_append (text : List Char) :
    ∃ k, text = stripZeros text ++ List.replicate k '0' := (stripEnd_spec '0' text).1

theorem getLast?_stripZeros (text : List Char) : (stripZeros text).getLast? ≠ some '0' :=
  (stripEnd_spec '0' text).2

/-- The number of the digits left, scaled by the zeros taken off, is the number of all. -/
theorem read_stripZeros (text : List Char) :
    read (stripZeros text) * 10 ^ (text.length - (stripZeros text).length) = read text := by
  obtain ⟨k, hk⟩ := stripZeros_append text
  have hl := congrArg List.length hk
  rw [List.length_append, List.length_replicate] at hl
  have hr := congrArg read hk
  rw [read_append, read_zeros, List.length_replicate, Nat.add_zero] at hr
  rw [hr, show text.length - (stripZeros text).length = k by omega, Nat.mul_comm]

theorem isDigit_stripZeros {text : List Char} (h : ∀ c ∈ text, c.isDigit = true) {c : Char}
    (hc : c ∈ stripZeros text) : c.isDigit = true := by
  obtain ⟨k, hk⟩ := stripZeros_append text
  exact h c (hk ▸ List.mem_append_left _ hc)

/-! ## A decimal without trailing zeros -/

/-- `decimal(n, scale, digits)` of `std.clock`: `n` divided by `scale`. -/
def decimal (n scale width : Nat) : List Char :=
  let rest := n % scale
  if rest = 0 then digits (n / scale)
  else digits (n / scale) ++ '.' :: stripZeros (padStart width (digits rest))

/-- What a decimal writes: `whole` and, unless it has no fraction, a `.` and the digits
`fraction`, of which the last isn't `0`. -/
structure Writes (text : List Char) (n scale : Nat) : Prop where
  parts : ∃ whole fraction : List Char,
    (∀ c ∈ whole, c.isDigit = true) ∧ (∀ c ∈ fraction, c.isDigit = true) ∧
    fraction.getLast? ≠ some '0' ∧
    text = whole ++ (if fraction = [] then [] else '.' :: fraction) ∧
    (read whole * 10 ^ fraction.length + read fraction) * scale = n * 10 ^ fraction.length

/-- `decimal` writes `n / scale` exactly, with no trailing zeros, and no point when the
fraction is zero. -/
theorem decimal_writes (n : Nat) {width : Nat} (hw : 0 < width) :
    Writes (decimal n (10 ^ width) width) n (10 ^ width) := by
  have hp : 0 < 10 ^ width := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod n (10 ^ width)
  constructor
  simp only [decimal]
  split
  · rename_i h
    refine ⟨digits (n / 10 ^ width), [], fun c hc => isDigit_digits hc, by simp, by simp,
      by simp, ?_⟩
    simp only [read_digits, List.length_nil, Nat.pow_zero, Nat.mul_one, h, Nat.add_zero] at *
    have : read [] = 0 := rfl
    rw [this, Nat.add_zero, Nat.mul_comm]; exact hdiv
  · rename_i h
    have hlt := Nat.mod_lt n hp
    have hlen := length_padStart (length_digits hlt hw)
    have hread := read_stripZeros (padStart width (digits (n % 10 ^ width)))
    rw [read_padStart, read_digits, hlen] at hread
    refine ⟨digits (n / 10 ^ width), stripZeros (padStart width (digits (n % 10 ^ width))),
      fun c hc => isDigit_digits hc,
      fun c hc => isDigit_stripZeros (fun c hc => isDigit_padStart (fun c hc => isDigit_digits hc) hc) hc,
      getLast?_stripZeros _, ?_, ?_⟩
    · rw [ite_eq_right]
      intro he
      rw [he] at hread
      have : read [] = 0 := rfl
      rw [this, Nat.zero_mul] at hread
      exact h hread.symm
    · have hle : (stripZeros (padStart width (digits (n % 10 ^ width)))).length ≤ width := by
        obtain ⟨k, hk⟩ := stripZeros_append (padStart width (digits (n % 10 ^ width)))
        have := congrArg List.length hk
        rw [List.length_append, hlen] at this; omega
      generalize stripZeros (padStart width (digits (n % 10 ^ width))) = f at *
      have hpow : 10 ^ width = 10 ^ f.length * 10 ^ (width - f.length) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [read_digits]
      calc (n / 10 ^ width * 10 ^ f.length + read f) * 10 ^ width
          = (10 ^ width * (n / 10 ^ width)) * 10 ^ f.length + read f * 10 ^ width := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (10 ^ f.length), ← Nat.mul_assoc,
              Nat.mul_comm (n / _)]
        _ = (10 ^ width * (n / 10 ^ width)) * 10 ^ f.length +
              (n % 10 ^ width) * 10 ^ f.length := by
            congr 1
            conv => lhs; rw [hpow]
            rw [Nat.mul_comm (10 ^ f.length), ← Nat.mul_assoc, hread]
        _ = n * 10 ^ f.length := by rw [← Nat.add_mul, hdiv]

end Stilt.Library.Text
