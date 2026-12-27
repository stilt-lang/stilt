import Stilt.Grammar.Symbols

/-!
# The tree form's trees

The tree that `parse --sexp` prints is made from the bottom up: each production gives
the trees that it prints as, from its tokens and from what the productions in it give.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- A tree as the Reference's tree form writes it: an atom, or a list in parentheses. -/
inductive Sx where
  | atom (w : Text)
  | list (items : List Sx)
  deriving Repr

/-- What a production is read from: its tokens, and what each production in it gives. -/
inductive Item where
  | leaf (t : Term) (a : Seen)
  | node (n : Name) (out : List Sx)

namespace Sx

/-- `(tag item…)`. -/
def tagged (tag : String) (items : List Sx) : Sx := .list (.atom tag.toList :: items)

mutual

/-- A tree's text. -/
def write : Sx → Text
  | atom w => w
  | list items => '(' :: writeAll items ++ [')']

/-- Trees separated by single spaces. -/
def writeAll : List Sx → Text
  | [] => []
  | [x] => write x
  | x :: xs => write x ++ ' ' :: writeAll xs

end

/-- A character of a string, as a string nested inside another value is shown. -/
def escape (c : Char) : Text :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n'] else if c = '\t' then ['\\', 't']
  else if c = '\r' then ['\\', 'r'] else if c = Char.ofNat 0 then ['\\', '0']
  else if c.toNat < 0x20 ∨ c.toNat = 0x7F then
    ['\\', 'u', '{'] ++ Nat.toDigits 16 c.toNat ++ ['}']
  else [c]

/-- The atom of a string: quoted, with its escapes. -/
def str (w : Text) : Sx := .atom ('"' :: w.flatMap escape ++ ['"'])

end Sx

/-! ## The text of a token -/

/-- A token as the tree form writes one outside a macro: as its spelling, or its text. -/
def spell : Tok → Text
  | .lower w | .upper w | .int w | .float w | .str w | .strHead w | .strMid w | .strTail w => w
  | .wildcard => ['_']
  | .keyword k => k.text
  | .format s => s.text
  | .punct p => p.text

/-- A macro's token: as written, a literal or a piece of an interpolated string as a string of its
text, and a separator as `;`. The two halves of `>>` are one token. -/
def tokenTree (a : Seen) : List Sx :=
  match a.class_ with
  | .secondHalf => []
  | .int | .float | .str | .strHead | .strMid | .strTail | .format => [.str (spell a.tok)]
  | _ => [.atom (spell a.tok)]

namespace Items

/-- Whether an item is this token, and no part of a production. -/
def isLeaf (t : Term) : Item → Bool
  | .leaf t' _ => t = t'
  | .node _ _ => false

def isPunct (p : Punct) : Item → Bool := isLeaf (.punct p)

/-- What the productions named `n` give. -/
def of (n : Name) (is : List Item) : List Sx :=
  is.flatMap fun
    | .node m out => if m = n then out else []
    | .leaf _ _ => []

/-- What the first production named `n` gives. -/
def first? (n : Name) (is : List Item) : Option Sx := (of n is).head?

/-- The trees of every production, in order. -/
def nodes (is : List Item) : List Sx :=
  is.flatMap fun
    | .node _ out => out
    | .leaf _ _ => []

def has (p : Punct) (is : List Item) : Bool := is.any (isPunct p)

def hasWord (k : Keyword) (is : List Item) : Bool := is.any (isLeaf (.keyword k))

/-- The text of an item, if it is a name. -/
def nameText : Item → Option Text
  | .leaf (.keyword .Self) _ => some Keyword.Self.text
  | .leaf .lower a | .leaf .notWithout a | .leaf .upper a | .leaf .lowerColon a | .leaf .upperColon a => some (spell a.tok)
  | _ => none

/-- The names joined by dots that begin some items, and the items after them. -/
def path : List Item → List Text × List Item
  | i :: rest =>
    match nameText i with
    | none => ([], i :: rest)
    | some w =>
      match rest with
      | d :: j :: more =>
        if isPunct .dot d && (nameText j).isSome then
          let (ws, after) := path (j :: more)
          (w :: ws, after)
        else ([w], rest)
      | _ => ([w], rest)
  | [] => ([], [])

def joined (ws : List Text) : Sx := .atom (['.'].intercalate ws)

/-- The first name among some items. -/
def name (is : List Item) : Sx := .atom ((is.findSome? nameText).getD [])

/-- The items split at each comma that is one of them. A comma at the end begins no part. -/
def parts : List Item → List (List Item)
  | [] => []
  | i :: is =>
    if isPunct .comma i then [] :: parts is
    else match parts is with
      | [] => [[i]]
      | p :: ps => (i :: p) :: ps

/-- The items inside a bracket that the first item opens, and those after it closes. The brackets
of an inner production are its own. -/
def group (close : Item → Bool) (is : List Item) : List Item × List Item :=
  let inner := is.tail.takeWhile (!close ·)
  (inner, is.drop (inner.length + 2))

/-- The items after the first that is `t`. -/
def afterLeaf (t : Term) (is : List Item) : List Item := (is.dropWhile (!isLeaf t ·)).tail

/-- `T` for `(T)`, and `(tuple T…)` for the rest. A spread always makes a tuple. -/
def tuple (inner : List Item) (part : List Item → List Sx) : Sx :=
  match parts inner with
  | [p] => if has .comma inner || has .dotDot p || p.any isSpread then .tagged "tuple" (part p)
    else (part p).head?.getD (.tagged "tuple" [])
  | ps => .tagged "tuple" (ps.flatMap part)
where
  isSpread : Item → Bool
    | .node .spread _ => true
    | _ => false

/-- `T`, or `(.. T)` after a `..`. -/
def spreadOr (is : List Item) : List Sx :=
  if has .dotDot is then [.tagged ".." (nodes is)] else nodes is

/-- Tokens inside a macro's brackets. -/
def tokenTrees (is : List Item) : List Sx :=
  is.flatMap fun
    | .node _ out => out
    | .leaf _ a => tokenTree a

/-- `(paren T…)`, `(bracket T…)` or `(brace T…)`, for items that begin with the bracket and end
with the one that closes it. -/
def brackets (is : List Item) : Sx :=
  let inner := tokenTrees is.tail.dropLast
  match is.head? with
  | some (.leaf (.punct .lparen) _) => .tagged "paren" inner
  | some (.leaf (.punct .lbracket) _) => .tagged "bracket" inner
  | _ => .tagged "brace" inner

end Items

end Stilt.Grammar
