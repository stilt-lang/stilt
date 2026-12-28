import Stilt.Library.Json.Reader

/-!
# The grammar of JSON

RFC 8259's grammar on UTF-8 bytes, with the value that each text stands for. `Reads d (.value
v) w` says that `w` is JSON text for `v` inside `d` arrays and objects, of which there may be
512 (std.json-parsing). It says nothing of how a text is read.
-/

namespace Stilt.Library.Json

open Encoding (Scalar encode)

/-- `ws`: spaces, tabs, line feeds and carriage returns. -/
def Ws (w : List Nat) : Prop := ∀ b ∈ w, isSpace b = true

/-- One or more digits. -/
def Digits (w : List Nat) : Prop := w ≠ [] ∧ ∀ b ∈ w, isDigit b = true

/-- `int`: `0`, or digits that don't begin with a `0`. -/
def Whole (w : List Nat) : Prop := w = [48] ∨ Digits w ∧ w.head? ≠ some 48

/-- `[ frac ]`. -/
def Fraction (w : List Nat) : Prop := w = [] ∨ ∃ ds, Digits ds ∧ w = 46 :: ds

/-- `[ exp ]`. -/
def Exponent (w : List Nat) : Prop :=
  w = [] ∨ ∃ e sign ds, (e = 101 ∨ e = 69) ∧ (sign = [] ∨ sign = [43] ∨ sign = [45]) ∧ Digits ds ∧
    w = e :: (sign ++ ds)

/-- `number = [ minus ] int [ frac ] [ exp ]`. -/
def Number (w : List Nat) : Prop :=
  ∃ sign whole fraction exponent, (sign = [] ∨ sign = [45]) ∧ Whole whole ∧ Fraction fraction ∧
    Exponent exponent ∧ w = sign ++ (whole ++ (fraction ++ exponent))

/-- `4HEXDIG`, and their number. -/
def Hex4 (w : List Nat) (n : Nat) : Prop :=
  ∃ a b c d x y z t, w = [a, b, c, d] ∧ hexValue a = some x ∧ hexValue b = some y ∧
    hexValue c = some z ∧ hexValue d = some t ∧ n = x * 4096 + y * 256 + z * 16 + t

/-- An escape, and the UTF-8 of the character it makes. A `\u` escape is a character that is
no surrogate, or half of a surrogate pair. -/
inductive Escape : List Nat → List Nat → Prop
  | letter {e c : Nat} : (e, c) ∈ escapes → Escape [92, e] [c]
  | unit {w : List Nat} {n : Nat} : Hex4 w n → Scalar n → Escape (92 :: 117 :: w) (encode n)
  | pair {w w' : List Nat} {n n' : Nat} : Hex4 w n → 0xd800 ≤ n ∧ n ≤ 0xdbff → Hex4 w' n' →
      0xdc00 ≤ n' ∧ n' ≤ 0xdfff →
      Escape (92 :: 117 :: (w ++ (92 :: 117 :: w')))
        (encode (0x10000 + (n - 0xd800) * 1024 + (n' - 0xdc00)))

/-- `*char`: what stands between the quotes of a string, and the UTF-8 of its text. The bytes
of a character above U+007F are all above 127. -/
inductive Chars : List Nat → List Nat → Prop
  | nil : Chars [] []
  | byte {b : Nat} {w t : List Nat} : 32 ≤ b → b ≠ 34 → b ≠ 92 → Chars w t → Chars (b :: w) (b :: t)
  | escape {e c w t : List Nat} : Escape e c → Chars w t → Chars (e ++ w) (c ++ t)

/-- What `Reads` says that a text stands for: a value, the elements of an array or the members
of an object. -/
inductive Item where
  | value (v : Value)
  | elements (vs : List Value)
  | members (ms : List (List Nat × Value))

/-- The text of an item, in `d` arrays and objects. -/
inductive Reads : Nat → Item → List Nat → Prop
  | null {d} : Reads d (.value .null) nullText
  | true {d} : Reads d (.value (.bool true)) trueText
  | false {d} : Reads d (.value (.bool false)) falseText
  | number {d w} : Number w → Reads d (.value (.number w)) w
  | text {d w t} : Chars w t → Reads d (.value (.text t)) (34 :: (w ++ [34]))
  | noElements {d a} : d < 512 → Ws a → Reads d (.value (.array [])) (91 :: (a ++ [93]))
  | array {d vs w} : d < 512 → Reads (d + 1) (.elements vs) w →
      Reads d (.value (.array vs)) (91 :: (w ++ [93]))
  | noMembers {d a} : d < 512 → Ws a → Reads d (.value (.object [])) (123 :: (a ++ [125]))
  | object {d ms w} : d < 512 → Reads (d + 1) (.members ms) w →
      Reads d (.value (.object ms)) (123 :: (w ++ [125]))
  | element {d a v w b} : Ws a → Reads d (.value v) w → Ws b →
      Reads d (.elements [v]) (a ++ (w ++ b))
  | elements {d a v w b vs w'} : Ws a → Reads d (.value v) w → Ws b → Reads d (.elements vs) w' →
      Reads d (.elements (v :: vs)) (a ++ (w ++ (b ++ 44 :: w')))
  | member {d a k t b c v w e} : Ws a → Chars k t → Ws b → Ws c → Reads d (.value v) w → Ws e →
      Reads d (.members [(t, v)]) (a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ e)))))
  | members {d a k t b c v w e ms w'} : Ws a → Chars k t → Ws b → Ws c → Reads d (.value v) w →
      Ws e → Reads d (.members ms) w' →
      Reads d (.members ((t, v) :: ms))
        (a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e ++ 44 :: w'))))))

/-- A JSON text: a value with whitespace before and after it. -/
def Text (w : List Nat) (v : Value) : Prop :=
  ∃ a b c, Ws a ∧ Reads 0 (.value v) b ∧ Ws c ∧ w = a ++ (b ++ c)

/-- What may follow a value: whitespace, a comma, a closing bracket or the end. -/
def Follow (r : List Nat) : Prop :=
  ∀ b ∈ r.head?, isSpace b = true ∨ b = 44 ∨ b = 93 ∨ b = 125

end Stilt.Library.Json
