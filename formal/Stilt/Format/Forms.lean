import Stilt.Format.Read

/-!
# The parts of the walk

What the walk of a tree is built from: a production's row of tokens and productions, each of these
with its `Doc` already made, and the shapes that many forms share, which are a row on one line, a
list in brackets, lines in braces and a chain of operators (syntax.format.line-width,
syntax.format.short-blocks, syntax.format.arms).
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- A part of a macro's arm, whose tokens are no expressions. -/
inductive Bit where
  /-- Another form, as it is. -/
  | form (d : Doc)
  /-- A token. `repeats` says whether it is the `*` or the `+` of a repetition. -/
  | tok (w : Word) (repeats : Bool)
  /-- A bracket of a group. A `block` has a line for each run of tokens between separators. -/
  | opens (w : Word) (block : Bool)
  | closes (w : Word) (block : Bool)
  | sep (block : Bool)

/-- What the forms around a form need of it besides its tokens. -/
structure Shape where
  /-- A block that opens on the line where the expression before it ends, or the arm of a one-arm
  `catch` that ends with such a block. -/
  fallback : Option Doc := none
  /-- A block, or an `if`, that is a branch of an `if` with an `else`. -/
  branch : Option Doc := none
  /-- A statement with its first expression in parentheses. -/
  wrapped : Option Doc := none
  /-- A `where` clause without the comma after its last bound. -/
  bare : Option Doc := none
  /-- A number, a string or a boolean, or a negated number. -/
  literal : Bool := false
  number : Bool := false
  quoted : Bool := false
  /-- A variable, or a pattern that binds one. -/
  name : Option Word := none
  /-- A closure whose body is a block: how many tokens come before the block. -/
  closure : Option Nat := none
  /-- An expression with `else`: how many tokens come before the block that ends it, if one does. -/
  orElse : Option (Option Nat) := none
  /-- A macro's pattern or template, or a part of one. -/
  bits : Option (List Bit) := none

/-- A form: its tokens, and its shape. -/
structure Form where
  doc : Doc
  shape : Shape := {}

/-- The parts that a form gives to a macro's arm. -/
def Form.bits (f : Form) : List Bit := f.shape.bits.getD [.form f.doc]

instance : Coe Doc Form := ⟨fun d => ⟨d, {}⟩⟩
instance : Inhabited Form := ⟨⟨.nil, {}⟩⟩

/-- A part of a production's row. -/
inductive Kid where
  | leaf (t : Term) (w : Word)
  | node (n : Name) (f : Form)
  /-- A separator, which is not written. -/
  | sep

/-! ## Tokens -/

/-- The keywords with a space on each side. The others are atoms, or stand before a name. -/
def spacedWords : List Keyword :=
  [.assert, .yield, .catch, .const, .else, .fn, .for, .if, .impl, .in, .inout, .let, .loop, .match,
    .module, .pub, .raise, .return, .test, .trait, .try, .type, .use, .var, .while, .effect,
    .handler, .with, .when, .unsafe]

/-- What a token does where nothing around it says more. -/
def kindOf (t : Term) (w : Word) : Kind :=
  match t with
  | .word .without | .word .because | .word .escaping | .withoutBrace => .spaced
  | .word _ => .word
  | .strHead => .strOpen
  | .strMid => .strMid
  | .strTail => .strClose
  | .format => .format
  | .close | .firstHalf | .secondHalf => .angleClose
  | .splice | .spread => .prefix
  | _ =>
    match w.tok with
    | .keyword k => if k ∈ spacedWords then .spaced else .word
    | .punct p =>
      match p with
      | .lparen | .lbracket => .opens
      | .rparen | .rbracket => .closes
      | .lbrace => .brace
      | .rbrace => .braceClose
      | .comma => .comma
      | .colon => .colon
      | .dot => .dot
      | .dotDot => .rest
      | .dotDotEq => .range
      | .lt => .angleOpen
      | .gt => .angleClose
      | .bang | .question => .word
      | _ => .spaced
    | _ => .word

def roleOf : Tok → Role
  | .punct p =>
    match p with
    | .lparen | .lbracket | .lbrace => .opens
    | .rparen | .rbracket | .rbrace => .closes
    | _ => .plain
  | _ => .plain

/-- A token of the source, which does what `k` says. -/
def Word.as (w : Word) (k : Kind) : Doc :=
  .tok { text := w.text, kind := k, role := roleOf w.tok, trivia := w.trivia }

/-- The `{` of a body. -/
def Word.asBody (w : Word) : Doc :=
  .tok { text := w.text, kind := .brace, role := .body, trivia := w.trivia }

/-- The comma that ends a list, which is written only where the line breaks after it, unless a
comment comes before it (`Token.mayGo`). -/
def Word.asLast (w : Word) : Doc :=
  .tok { text := w.text, kind := .comma, trivia := w.trivia, optional := true }

/-- A comma that the source doesn't write. -/
def lastComma : Doc := .tok { text := [','], kind := .comma, optional := true }

namespace Kid

def is (t : Term) : Kid → Bool
  | leaf t' _ => t = t'
  | node _ _ | sep => false

def isPunct (p : Punct) (k : Kid) : Bool := k.is (.punct p)

/-- An integer in another base than ten. -/
def based : Kid → Bool
  | .leaf .int w => (w.text matches '0' :: 'x' :: _ | '0' :: 'o' :: _ | '0' :: 'b' :: _)
  | _ => false

def isNode (n : Name) : Kid → Bool
  | leaf _ _ | sep => false
  | node m _ => m = n

/-- Whether it is a bracket that opens, or one that closes. -/
def opens : Kid → Bool
  | leaf _ w => roleOf w.tok = .opens
  | node _ _ | sep => false

def closes : Kid → Bool
  | leaf _ w => roleOf w.tok = .closes
  | node _ _ | sep => false

/-- Whether a `..` that it follows stands alone. -/
def endsRest (k : Kid) : Bool := k.closes || k.isPunct .comma

end Kid

/-! ## Rows on one line -/

/-- A row whose tokens stay on one line. `marks` says whether each element of its brackets begins at
its first token, for the lines that a comment breaks. A separator isn't written. -/
def rowAs (kind : Term → Word → Kind) (marks : Bool) : List Kid → Doc
  | [] => .nil
  | .node _ f :: ks => f.doc ++ rowAs kind marks ks
  | .sep :: ks => rowAs kind marks ks
  | .leaf t w :: ks =>
    let k := if t = .punct .dotDot ∧ ks.head?.all (·.endsRest) then .word else kind t w
    let d := w.as k
    (if marks && (roleOf w.tok = .opens || t = .punct .comma) then d ++ .element else d)
      ++ rowAs kind marks ks

def row (ks : List Kid) : Doc := rowAs kindOf (ks.any (·.opens)) ks

/-- A row whose braces have no space inside, as those of a function's row do. -/
def tightRow (ks : List Kid) : Doc :=
  rowAs (fun t w => match w.tok with
    | .punct .lbrace => .rowOpen
    | .punct .rbrace => .rowClose
    | _ => kindOf t w) true ks

/-! ## Lists -/

/-- The elements of a list, each with the comma after it. -/
def elements : List Kid → List (List Kid × Option Word)
  | [] => []
  | .leaf (.punct .comma) w :: ks => ([], some w) :: elements ks
  | k :: ks =>
    match elements ks with
    | (e, c) :: es => (k :: e, c) :: es
    | [] => [([k], none)]

/-- How a list is laid out. -/
structure Style where
  kind : Kind
  /-- Whether one element without a comma is in parentheses that only group it. -/
  tuple : Bool := false
  /-- Whether a closure's block may end it on the line of its start. -/
  args : Bool := false
  /-- Whether it fills its lines when it holds only literals. -/
  fill : Bool := false

/-- A list in brackets. -/
structure Listed where
  /-- Its tokens, when some after it are tied to it. -/
  doc : (tied : Nat) → Doc
  /-- The tokens of the list up to the one that ends its start: a closure's `{`, or its own
  bracket. A list that never breaks has none. -/
  hug : Option Nat := none

/-- Whether an element is a `..` that stands for others, after which no comma is written. -/
def isRest : List Kid → Bool
  | [.leaf (.punct .dotDot) _] => true
  | [.leaf (.punct .dotDot) _, .leaf _ _] => true
  | _ => false

/-- Whether an element spreads others, which a tuple of one does without a comma. -/
def spreads : List Kid → Bool
  | .leaf (.punct .dotDot) _ :: _ => true
  | .node .spread _ :: _ => true
  | _ => false

/-- How many tokens of an argument come before the block of its closure, if it is one. -/
def closureOf : List Kid → Option Nat
  | .leaf _ _ :: ks => (closureOf ks).map (· + 1)
  | .node _ f :: _ => f.shape.closure
  | .sep :: ks => closureOf ks
  | [] => none

/-- The elements of a list after its bracket, `at` tokens from its start, and where the block of the
last one begins, if it is a closure with a block. -/
def listElements (st : Style) (gap : Break) (restLast : Bool) : (first : Bool) → (at_ : Nat) →
    List (List Kid × Option Word) → Doc × Option Nat
  | _, _, [] => (.nil, none)
  | first, at_, (e, c) :: es =>
    let d := row e
    let gap' := if first && gap = .fill then .soft else gap
    let comma : Doc := match c with
      | none => .nil
      | some w =>
        if !es.isEmpty || st.tuple && first && !restLast then w.as .comma ++ .element
        else if restLast && w.mayGo then .nil
        else w.asLast
    let (rest, hug) := listElements st gap restLast false (at_ + d.size + comma.size) es
    (.gap gap' ++ .element ++ d ++ comma ++ rest,
      if es.isEmpty then (if st.args then (closureOf e).map (at_ + ·) else none) else hug)

/-- Whether every element is a literal, and no comment stands in a list. -/
def onlyLiterals (es : List (List Kid × Option Word)) (inner : Doc) (close : Word) : Bool :=
  (es.all fun
    | ([.node _ f], _) => f.shape.literal
    | _ => false)
    && !close.trivia.comments && inner.tokens.all (!·.trivia.comments)

/-- A list between two brackets. An empty one never breaks, nor does one that holds a string alone,
which no break would shorten. -/
def listed (st : Style) (o : Word) (inner : List Kid) (c : Word) : Listed :=
  let es := elements inner
  let open_ := o.as st.kind ++ .element
  let close := c.as (if st.kind = .brace then .braceClose else .closes)
  match es with
  | [] => { doc := fun _ => open_ ++ close }
  | [(e, comma)] =>
    let one : Bool := match e with
      | [.node _ f] => f.shape.quoted
      | _ => false
    if st.tuple && comma.isNone && !spreads e then { doc := fun _ => open_ ++ row e ++ close }
    else if one then
      { doc := fun _ => open_ ++ (listElements st .never false true 1 es).1 ++ close }
    else broken es open_ close
  | _ => broken es open_ close
where
  broken (es : List (List Kid × Option Word)) (open_ close : Doc) : Listed :=
    let restLast := es.getLast?.any (isRest ·.1)
    let gap := if st.fill && onlyLiterals es (row inner) c then .fill else .soft
    let (ds, hug) := listElements st gap restLast true 1 es
    let comma : Doc := if restLast || es.getLast?.any (·.2.isSome) then .nil else lastComma
    { doc := fun tied => .group false hug tied (open_ ++ ds ++ comma ++ .gap .soft ++ close)
      hug := some (hug.getD 0) }

/-- The parts of a row before a bracket, in the brackets, and after them. -/
structure Split where
  before : List Kid
  opens : Word
  inner : List Kid
  closes : Word
  after : List Kid

/-- Splits a row at its first bracket `o` and the next `c`. -/
def split? (o c : Punct) (ks : List Kid) : Option Split :=
  let (before, ks) := ks.span (!·.isPunct o)
  match ks with
  | .leaf _ a :: ks =>
    let (inner, ks) := ks.span (!·.isPunct c)
    match ks with
    | .leaf _ z :: ks => some ⟨before, a, inner, z, ks⟩
    | _ => none
  | _ => none

/-! ## Braces -/

/-- Entries in braces, one per line, or on the line of the braces when `short` allows one there and
there is one, or when there is none. `grouped` says whether the braces decide it alone. -/
def braces (short grouped : Bool) (o : Doc) (ds : List Doc) (c : Word) : Doc :=
  let brk := if ds.length = 0 ∨ short ∧ ds.length = 1 then .soft else .always
  let d := o ++ .all (ds.map fun d => .gap brk ++ .element ++ d) ++ .gap brk ++ c.as .braceClose
  if grouped && brk = .soft then .group false none 0 d else d

/-- The parts of a row between its separators. Neither these nor the commas between arms are
written, but for a comma that a comment comes before. -/
def forms (ks : List Kid) : List Form :=
  ks.filterMap fun
    | .node _ f => some f
    | .sep => none
    | .leaf t w =>
      if t = .punct .comma ∧ w.mayGo then none else some (w.as (kindOf t w))

/-- The first part of a row, those between, and the last, if they are two tokens at least. -/
def ends? (ks : List Kid) : Option (Word × List Kid × Word) :=
  match ks with
  | .leaf _ o :: ks =>
    match ks.getLast? with
    | some (.leaf _ c) => some (o, ks.dropLast, c)
    | _ => none
  | _ => none

/-- A row that ends with members in braces: an impl's, a trait's or an effect's. -/
def withMembers (ks : List Kid) : Doc :=
  let (front, rest) := ks.span (!·.isPunct .lbrace)
  match ends? rest with
  | some (o, inner, c) => row front ++ braces false true o.asBody ((forms inner).map (·.doc)) c
  | none => row ks

end Stilt.Format
