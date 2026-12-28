import Stilt.Library.Encoding.Utf8

/-!
# Reading JSON text

The parser of `std.json` (std.json-parsing), on the bytes of the text. A reader holds the text
and a position in it, which here is the bytes from the position on: `peek` looks at the first
and `r.at += 1` drops it. A reader that fails gives the bytes from the position where it
fails, and `position` makes the line and the column of them.

`array` and `object` are loops around `value`, which calls them. They take a number of turns
here, which `value` counts down, and `parse` gives them more than a text can need
(`value_turns` in `Stilt.Library.Json.Errors`).
-/

namespace Stilt.Library.Json

/-- `Value`. A number and a string hold the UTF-8 of their text. -/
inductive Value where
  | null
  | bool (b : Bool)
  | number (text : List Nat)
  | text (s : List Nat)
  | array (items : List Value)
  | object (members : List (List Nat × Value))

/-- What a reader gives: a result and the bytes left, or the bytes where it failed. -/
scoped notation:max "Read " A:max => Except (List Nat) (A × List Nat)

/-- `peek(r)`: the next byte, or 0 at the end of the text. -/
def peek (r : List Nat) : Nat := r.headD 0

def isDigit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

def isSpace (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-- `space(inout r)`. -/
def space : List Nat → List Nat
  | [] => []
  | b :: r => if isSpace b then space r else b :: r

/-- `word(inout r, w)`. -/
def word : List Nat → List Nat → Read Unit
  | [], r => .ok ((), r)
  | b :: w, r => if peek r ≠ b then .error r else word w r.tail

/-! ## Numbers -/

/-- The `while` of `digits`. -/
def skipDigits : List Nat → List Nat
  | [] => []
  | b :: r => if isDigit b then skipDigits r else b :: r

/-- `digits(inout r)`. -/
def digits (r : List Nat) : Read Unit :=
  if isDigit (peek r) then .ok ((), skipDigits r) else .error r

/-- The second line of `number`. -/
def whole (r : List Nat) : Read Unit := if peek r = 48 then .ok ((), r.tail) else digits r

/-- The third line of `number`. -/
def fraction (r : List Nat) : Read Unit := if peek r = 46 then digits r.tail else .ok ((), r)

/-- The `if` of `number` that reads an exponent. -/
def exponent (r : List Nat) : Read Unit :=
  if peek r = 101 ∨ peek r = 69 then
    digits (if peek r.tail = 43 ∨ peek r.tail = 45 then r.tail.tail else r.tail)
  else .ok ((), r)

/-- `number(inout r)`: a sign, a whole part, a fraction and an exponent, and the bytes that
they took. -/
def number (r : List Nat) : Read Value := do
  let (_, s) ← whole (if peek r = 45 then r.tail else r)
  let (_, s) ← fraction s
  let (_, s) ← exponent s
  return (.number (r.take (r.length - s.length)), s)

/-! ## Strings -/

/-- The value of a hexadecimal digit. -/
def hexValue (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 55)
  else none

/-- `hex(inout r, lo, hi)`. -/
def hex (lo hi : Nat) (r : List Nat) : Read Nat :=
  match hexValue (peek r) with
  | some n => if n < lo ∨ n > hi then .error r else .ok (n, r.tail)
  | none => .error r

/-- `unit(inout r, low)`. -/
def unit (low : Bool) (r : List Nat) : Read Nat := do
  let (a, r) ← hex (if low then 13 else 0) (if low then 13 else 15) r
  let (b, r) ← hex (if low then 12 else 0) (if low || a != 13 then 15 else 11) r
  let (c, r) ← hex 0 15 r
  let (d, r) ← hex 0 15 r
  return (a * 4096 + b * 256 + c * 16 + d, r)

/-- `escapes`: each letter of an escape and the character that it makes. -/
def escapes : List (Nat × Nat) :=
  [(34, 34), (92, 92), (47, 47), (98, 8), (102, 12), (110, 10), (114, 13), (116, 9)]

/-- `scalar(code)`. -/
def scalar (code : Nat) : List Nat := if Encoding.Scalar code then Encoding.encode code else []

/-- `escape(inout r)`, from the backslash. A first unit from 0xd800 to 0xdbff is a high
surrogate, which a low one follows. -/
def escape (r : List Nat) : Read (List Nat) := do
  let r := r.tail
  match escapes.find? (fun e => e.1 == peek r) with
  | some (_, c) => return ([c], r.tail)
  | none =>
    let (_, r) ← word [117] r
    let (first, r) ← unit false r
    if first < 0xd800 ∨ first > 0xdbff then return (scalar first, r)
    let (_, r) ← word [92, 117] r
    let (second, r) ← unit true r
    return (scalar (0x10000 + (first - 0xd800) * 1024 + second - 0xdc00), r)

/-- The loop of `string`, with the pieces so far, joined, and the bytes from the start of the
piece being read. A turn takes at least one byte. -/
def stringLoop : Nat → List Nat → List Nat → List Nat → Read (List Nat)
  | 0, _, _, r => .error r
  | turns + 1, out, start, r =>
    let b := peek r
    let piece := start.take (start.length - r.length)
    if b = 34 then .ok (out ++ piece, r.tail)
    else if b < 32 then .error r
    else if b = 92 then
      match escape r with
      | .error e => .error e
      | .ok (c, r) => stringLoop turns (out ++ piece ++ c) r r
    else stringLoop turns out start r.tail

/-- `string(inout r)`, from the opening quote. -/
def string (r : List Nat) : Read (List Nat) := stringLoop (r.length + 1) [] r.tail r.tail

/-! ## Values -/

def nullText : List Nat := [110, 117, 108, 108]
def trueText : List Nat := [116, 114, 117, 101]
def falseText : List Nat := [102, 97, 108, 115, 101]

mutual

/-- `value(inout r, depth)`. -/
def value : Nat → Nat → List Nat → Read Value
  | 0, _, r => .error r
  | turns + 1, depth, r =>
    let r := space r
    let b := peek r
    if (b = 91 ∨ b = 123) ∧ depth = 512 then .error r
    else if b = 110 then (word nullText r).map fun p => (.null, p.2)
    else if b = 116 then (word trueText r).map fun p => (.bool true, p.2)
    else if b = 102 then (word falseText r).map fun p => (.bool false, p.2)
    else if b = 34 then (string r).map fun p => (.text p.1, p.2)
    else if b = 91 then
      let r := space r.tail
      if peek r = 93 then .ok (.array [], r.tail)
      else (array turns (depth + 1) [] r).map fun p => (.array p.1, p.2)
    else if b = 123 then
      let r := space r.tail
      if peek r = 125 then .ok (.object [], r.tail)
      else (object turns (depth + 1) [] r).map fun p => (.object p.1, p.2)
    else if b = 45 ∨ isDigit b then number r
    else .error r

/-- The loop of `array`, after the elements `items`. -/
def array : Nat → Nat → List Value → List Nat → Read (List Value)
  | 0, _, _, r => .error r
  | turns + 1, depth, items, r => do
    let (v, r) ← value turns depth r
    let r := space r
    if peek r = 93 then .ok (items ++ [v], r.tail)
    else if peek r ≠ 44 then .error r
    else array turns depth (items ++ [v]) r.tail

/-- The loop of `object`, after the members `members`. -/
def object : Nat → Nat → List (List Nat × Value) → List Nat → Read (List (List Nat × Value))
  | 0, _, _, r => .error r
  | turns + 1, depth, members, r => do
    let r := space r
    if peek r ≠ 34 then .error r
    else
      let (name, r) ← string r
      let r := space r
      if peek r ≠ 58 then .error r
      else
        let (v, r) ← value turns depth r.tail
        let r := space r
        if peek r = 125 then .ok (members ++ [(name, v)], r.tail)
        else if peek r ≠ 44 then .error r
        else object turns depth (members ++ [(name, v)]) r.tail

end

/-- The turns that a text of these bytes can need. -/
def enough (r : List Nat) : Nat := 2 * r.length + 2

/-- `parse(text)`, whose failures are the bytes from their position on. -/
def parseBytes (text : List Nat) : Except (List Nat) Value := do
  let (v, r) ← value (enough text) 0 text
  let r := space r
  if r ≠ [] then .error r else .ok v

/-- The line and the column of the end of `before`, which `fail` counts. -/
def position (before : List Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut column := 1
  for b in before do
    if b = 10 then
      line := line + 1
      column := 1
    else if b < 0x80 ∨ b ≥ 0xc0 then column := column + 1
  return (line, column)

/-- `parse(text)`, whose failures are `Syntax(line, column)`. -/
def parse (text : List Nat) : Except (Nat × Nat) Value :=
  (parseBytes text).mapError fun r => position (text.take (text.length - r.length))

end Stilt.Library.Json
