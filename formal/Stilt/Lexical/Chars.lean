/-!
# Characters and texts

The lexer reads a list of characters. This module gives the classes of characters
that the tokens are made of, and a way to write the text of a token as a list that
the kernel computes with.
-/

namespace Stilt.Lexical

/-- A piece of source text. -/
abbrev Text := List Char

/-- `text% "fn"` is the list `['f', 'n']`, built when the term is elaborated. -/
macro "text% " s:str : term => do
  let chars := s.getString.toList.map Lean.Syntax.mkCharLit
  `([$(chars.toArray),*])

deriving instance DecidableEq for Except

/-- A character that begins an identifier: `[A-Za-z_]`. -/
def isWordStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- A character that continues an identifier: `[A-Za-z0-9_]`. -/
def isWordChar (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_'

/-- A digit of an octal literal. -/
def isOctal (c : Char) : Bool := '0' ≤ c && c ≤ '7'

/-- A digit of a binary literal. -/
def isBinary (c : Char) : Bool := c == '0' || c == '1'

/-- A digit of a hexadecimal literal, of either case. -/
def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Whether a text begins with a character of a class. -/
def startsWith (p : Char → Bool) : Text → Bool
  | [] => false
  | c :: _ => p c

@[simp] theorem startsWith_nil (p : Char → Bool) : startsWith p [] = false := rfl
@[simp] theorem startsWith_cons (p : Char → Bool) (c : Char) (cs : Text) :
    startsWith p (c :: cs) = p c := rfl

theorem isWordChar_of_start {c : Char} (h : isWordStart c) : isWordChar c := by
  simp only [isWordStart, isWordChar, Bool.or_eq_true] at *
  rcases h with h | h <;> simp [h]

theorem isWordChar_of_digit {c : Char} (h : c.isDigit) : isWordChar c := by
  simp [isWordChar, h]

/-- `takeWhile` finds the longest run of a class: what it leaves doesn't begin with the class. -/
theorem startsWith_dropWhile (p : Char → Bool) (cs : Text) :
    startsWith p (cs.dropWhile p) = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · rename_i h
      simpa using h

/-- A run of a class that the class doesn't continue is what `takeWhile` takes. -/
theorem takeWhile_run {p : Char → Bool} {w rest : Text} (hw : ∀ c ∈ w, p c)
    (hr : startsWith p rest = false) : (w ++ rest).takeWhile p = w := by
  induction w with
  | nil => cases rest with
    | nil => rfl
    | cons c cs => simp_all
  | cons c w ih => simp_all

theorem dropWhile_run {p : Char → Bool} {w rest : Text} (hw : ∀ c ∈ w, p c)
    (hr : startsWith p rest = false) : (w ++ rest).dropWhile p = rest := by
  induction w with
  | nil => cases rest with
    | nil => rfl
    | cons c cs => simp_all
  | cons c w ih => simp_all

theorem mem_takeWhile {p : Char → Bool} {cs : Text} {c : Char} (h : c ∈ cs.takeWhile p) :
    p c := by
  induction cs with
  | nil => cases h
  | cons a cs ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact ih h
    · cases h

end Stilt.Lexical
