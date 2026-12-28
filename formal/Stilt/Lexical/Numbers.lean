import Stilt.Lexical.Chars

/-!
# Number literals

The grammar of integer and float literals, and a scanner that finds the longest
literal a text begins with. A literal that a letter, a digit or `_` follows is
malformed, and so is a base's prefix without a digit of the base.
-/

namespace Stilt.Lexical

/-- One or more digits of a class, with `_` only between two of them. -/
inductive Digits (d : Char → Bool) : Text → Prop where
  | one {c : Char} : d c → Digits d [c]
  | next {c : Char} {w : Text} : d c → Digits d w → Digits d (c :: w)
  | sep {c : Char} {w : Text} : d c → Digits d w → Digits d (c :: '_' :: w)

/-- A decimal integer literal: `0`, or digits that don't begin with `0`. -/
def Decimal (w : Text) : Prop := w = ['0'] ∨ Digits Char.isDigit w ∧ w.head? ≠ some '0'

/-- One or more digits, with no `_`. -/
def Plain (w : Text) : Prop := w ≠ [] ∧ ∀ c ∈ w, c.isDigit

/-- An exponent: `e` or `E`, an optional sign, and digits, which may begin with `0`. -/
inductive Exponent : Text → Prop where
  | plain {m : Char} {w : Text} : m = 'e' ∨ m = 'E' → Plain w → Exponent (m :: w)
  | signed {m s : Char} {w : Text} :
      m = 'e' ∨ m = 'E' → s = '+' ∨ s = '-' → Plain w → Exponent (m :: s :: w)

inductive NumberKind where
  | int | float
  deriving DecidableEq, Repr

/-- The digits of the base that a prefix's letter names. -/
def baseOf (c : Char) : Option (Char → Bool) :=
  if c = 'x' then some isHex else if c = 'o' then some isOctal
  else if c = 'b' then some isBinary else none

/-- The number literals: `0`, `12_000`, `0xFF`, `0.5`, `1e-05` and `2.5E3`. -/
inductive IsNumber : NumberKind → Text → Prop where
  | decimal {w : Text} : Decimal w → IsNumber .int w
  | based {p : Char} {d : Char → Bool} {w : Text} :
      baseOf p = some d → Digits d w → IsNumber .int ('0' :: p :: w)
  | fraction {i f : Text} :
      Decimal i → Digits Char.isDigit f → IsNumber .float (i ++ '.' :: f)
  | exponent {i e : Text} : Decimal i → Exponent e → IsNumber .float (i ++ e)
  | both {i f e : Text} : Decimal i → Digits Char.isDigit f → Exponent e →
      IsNumber .float (i ++ '.' :: (f ++ e))

/-! ## The scanner -/

/-- The length of the longest run of digits that a text begins with, 0 if there is none. -/
def digits (d : Char → Bool) : Text → Nat
  | [] => 0
  | [c] => if d c then 1 else 0
  | c :: e :: cs =>
    if d c then
      if e = '_' then
        match digits d cs with
        | 0 => 1
        | n + 1 => n + 3
      else digits d (e :: cs) + 1
    else 0

/-- The length of the decimal integer that a text begins with. -/
def decimal : Text → Nat
  | '0' :: _ => 1
  | cs => digits Char.isDigit cs

/-- The length of the `.` and the digits that a text begins with. -/
def fraction : Text → Nat
  | '.' :: cs => match digits Char.isDigit cs with
    | 0 => 0
    | n + 1 => n + 2
  | _ => 0

/-- The length of the run of decimal digits that a text begins with. -/
def plain (cs : Text) : Nat := (cs.takeWhile Char.isDigit).length

/-- The length of the exponent that a text begins with. -/
def exponent : Text → Nat
  | m :: s :: cs =>
    if m = 'e' ∨ m = 'E' then
      if s = '+' ∨ s = '-' then
        match plain cs with
        | 0 => 0
        | n + 1 => n + 3
      else
        match plain (s :: cs) with
        | 0 => 0
        | n + 1 => n + 2
    else 0
  | _ => 0

/-- The digits of the base whose prefix a text begins with, `0x`, `0o` or `0b`. -/
def basePrefix : Text → Option (Char → Bool)
  | '0' :: p :: _ => baseOf p
  | _ => none

/-- The longest literal that a text that begins with a digit begins with: its kind and its
length. -/
def number (cs : Text) : NumberKind × Nat :=
  match basePrefix cs with
  | some d => (.int, digits d (cs.drop 2) + 2)
  | none =>
    let i := decimal cs
    let f := fraction (cs.drop i)
    let e := exponent (cs.drop (i + f))
    (if f + e = 0 then .int else .float, i + f + e)

/-- Whether a text begins with a leading zero: a `0` that a digit or `_` follows. -/
def leadingZero : Text → Bool
  | '0' :: c :: _ => c.isDigit || c == '_'
  | _ => false

/-- Reads a number literal with no leading zero. -/
def scanNumber (cs : Text) : Except Nat (NumberKind × Nat) :=
  let (k, n) := number cs
  if (basePrefix cs).isSome ∧ n = 2 then .error 2
  else if startsWith isWordChar (cs.drop n) then .error n
  else .ok (k, n)

/-- Reads a number literal: its kind and its length, or how many characters come before the first
one at which it breaks its grammar. -/
def readNumber (cs : Text) : Except Nat (NumberKind × Nat) :=
  if leadingZero cs then .error 0 else scanNumber cs

/-- Reads the digits that directly follow a `.`: a decimal integer, whatever comes after it. -/
def readIndex (cs : Text) : Except Nat Nat :=
  if leadingZero cs then .error 0 else
  if startsWith isWordChar (cs.drop (decimal cs)) then .error (decimal cs)
  else .ok (decimal cs)

/-! ## The scanner finds the longest literal -/

theorem Digits.ne_nil {d : Char → Bool} {w : Text} (h : Digits d w) : w ≠ [] := by
  cases h <;> simp

theorem Digits.length_pos {d : Char → Bool} {w : Text} (h : Digits d w) : 0 < w.length :=
  List.length_pos_iff.2 h.ne_nil

/-- The first digit of a run. -/
theorem Digits.head {d : Char → Bool} {c : Char} {w : Text} (h : Digits d (c :: w)) : d c := by
  cases h <;> assumption

/-- What the scanner takes is a run of digits. -/
theorem digits_take (d : Char → Bool) (cs : Text) (h : 0 < digits d cs) :
    Digits d (cs.take (digits d cs)) := by
  fun_induction digits d cs with
  | case1 => simp at h
  | case2 c hc => simpa using .one hc
  | case3 c hc => simp at h
  | case4 c cs hc hn _ => simpa using .one hc
  | case5 c cs hc n hn ih =>
    rw [hn] at ih
    have := ih (by omega)
    simpa using Digits.sep hc this
  | case6 c e cs hc he ih =>
    rw [List.take_succ_cons]
    by_cases h0 : 0 < digits d (e :: cs)
    · exact .next hc (ih h0)
    · have : digits d (e :: cs) = 0 := by omega
      rw [this]
      simpa using .one hc
  | case7 c e cs hc => simp at h

theorem digits_le (d : Char → Bool) (cs : Text) : digits d cs ≤ cs.length := by
  fun_induction digits d cs <;> simp_all <;> omega

/-- No longer prefix of the text is a run of digits. -/
theorem digits_max {d : Char → Bool} (hd : d '_' = false) {cs w : Text} (hw : Digits d w)
    (hp : w <+: cs) : w.length ≤ digits d cs := by
  induction hw generalizing cs with
  | one hc =>
    obtain ⟨r, rfl⟩ := hp
    cases r with
    | nil => simp [digits, hc]
    | cons e r =>
      simp only [List.cons_append, List.nil_append, digits, hc, ite_true]
      split
      · split <;> simp
      · simp
  | @next c w hc hw ih =>
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨e, v, rfl⟩ := List.exists_cons_of_ne_nil hw.ne_nil
    have he : e ≠ '_' := by
      rintro rfl
      exact absurd hw.head (by simp [hd])
    have := ih ⟨r, rfl⟩
    simp only [List.cons_append] at this ⊢
    simp only [digits, hc, ite_true, he, ite_false]
    simp only [List.length_cons] at this ⊢
    omega
  | @sep c w hc hw ih =>
    obtain ⟨r, rfl⟩ := hp
    have := ih ⟨r, rfl⟩
    have hpos := hw.length_pos
    simp only [List.cons_append, digits, hc, ite_true]
    split
    · omega
    · simp only [List.length_cons]
      omega

/-- A run of digits that neither a digit nor `_` follows is all that the scanner takes. -/
theorem digits_append {d : Char → Bool} (hd : d '_' = false) {w r : Text} (hw : Digits d w)
    (hr : startsWith (fun c => d c || c == '_') r = false) : digits d (w ++ r) = w.length := by
  induction hw with
  | one hc =>
    cases r with
    | nil => simp [digits, hc]
    | cons e r =>
      simp only [startsWith_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr
      have : digits d (e :: r) = 0 := by cases r <;> simp [digits, hr.1]
      simp [digits, hc, hr.2, this]
  | @next c w hc hw ih =>
    obtain ⟨e, v, rfl⟩ := List.exists_cons_of_ne_nil hw.ne_nil
    have he : e ≠ '_' := by
      rintro rfl
      exact absurd hw.head (by simp [hd])
    simp only [List.cons_append] at ih ⊢
    simp [digits, hc, he, ih]
  | @sep c w hc hw ih =>
    have hpos := hw.length_pos
    simp only [List.cons_append, digits, hc, ite_true]
    split
    · omega
    · simp only [List.length_cons]
      omega

end Stilt.Lexical
