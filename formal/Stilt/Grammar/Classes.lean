import Stilt.Lexical.Stream

/-!
# The classes of tokens

The parser chooses by the class of the next token. A class says how a token is
written, and what the rules that settle the grammar's choices need to know of the
tokens after it: whether a `:` follows a name, for one. `classify` gives each token
its class, before the parser reads any.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The classes of tokens. -/
inductive Class where
  | punct (p : Punct)
  /-- A `{` that begins a record, and never a block: a `lower` and a `:`, a `..`, a spread, or a
  splice and a `:` follow it (syntax.record-literal-braces, syntax.quotes). -/
  | recordBrace
  /-- A `{` that a `lower` or a splice, then a `,` or a `}` follow. -/
  | nameBrace
  /-- The two halves of `>>`, each of which can close a list of type arguments
  (syntax.closing-angle-brackets). -/
  | firstHalf | secondHalf
  /-- The `$` of a splice, and that of a spread. A `$` of the class `punct .dollar` is outside every
  quote. -/
  | spliceDollar | spreadDollar
  | keyword (k : Keyword)
  /-- A contextual keyword, and one that a `:` follows. -/
  | word (w : Contextual) | wordColon (w : Contextual)
  /-- A `without` that a `{` follows (syntax.function-type-limits), and one that a `.` follows
  (syntax.contextual-keywords). -/
  | withoutBrace | withoutDot
  | lower | lowerColon | upper | upperColon
  | wildcard | int | float
  | str | strHead | strMid | strTail | format
  | doc
  /-- A doc comment that comes before no declaration's line, which no production takes. -/
  | strayDoc
  | endOfFile
  deriving DecidableEq, Repr

/-- The number of a class. -/
def Class.index : Class → Nat
  | punct p => p.ctorIdx
  | recordBrace => 60 | nameBrace => 61 | firstHalf => 62 | secondHalf => 63
  | spliceDollar => 64 | spreadDollar => 65
  | withoutBrace => 66 | lower => 67 | lowerColon => 68 | upper => 69 | upperColon => 70
  | wildcard => 71 | int => 72 | float => 73 | str => 74 | strHead => 75 | strMid => 76
  | strTail => 77 | format => 78 | doc => 79 | strayDoc => 80 | endOfFile => 81 | withoutDot => 82
  | keyword k => 90 + k.ctorIdx
  | word w => 140 + w.ctorIdx
  | wordColon w => 170 + w.ctorIdx

/-- A token as the parser reads it: its class, the token, where it is, and the text of the doc
comments that it stands for. -/
structure Seen where
  class_ : Class
  tok : Tok
  offset : Nat := 0
  line : Nat := 0
  docs : List Text := []
  deriving DecidableEq, Repr

/-! ## What follows a token -/

/-- What comes after the bracket that closes the `depth` innermost open ones. -/
def afterClose : (depth : Nat) → List Tok → List Tok
  | 0, ts => ts
  | _, [] => []
  | d + 1, t :: ts =>
    match t with
    | .punct p =>
      if p.opens then afterClose (d + 2) ts
      else if p.closes then afterClose d ts else afterClose (d + 1) ts
    | _ => afterClose (d + 1) ts

/-- Whether a `:`, or else a `,` or a `}`, comes after the name that begins a `{…}`. -/
def braceName : List Tok → Class
  | .punct .colon :: _ => .recordBrace
  | .punct .comma :: _ | .punct .rbrace :: _ => .nameBrace
  | _ => .punct .lbrace

/-- The class of a `{`, by what comes after it. -/
def braceClass : List Tok → Class
  | .punct .dotDot :: _ | .punct .dollar :: .punct .dotDot :: _ => .recordBrace
  | .lower _ :: ts | .punct .dollar :: .lower _ :: ts => braceName ts
  | .punct .dollar :: .punct .lparen :: ts => braceName (afterClose 1 ts)
  | _ => .punct .lbrace

/-- The class of a `$`. A splice stands only in a quote (syntax.quotes). -/
def dollarClass (quoted : Bool) (ts : List Tok) : Class :=
  if quoted then if ts.head? = some (.punct .dotDot) then .spreadDollar else .spliceDollar
  else .punct .dollar

def lowerClass (w : Text) (ts : List Tok) : Class :=
  let colon : Bool := ts.head? = some (.punct .colon)
  match Contextual.ofText? w with
  | none => if colon then .lowerColon else .lower
  | some k =>
    if colon then .wordColon k
    else if k = .without ∧ ts.head? = some (.punct .lbrace) then .withoutBrace
    else if k = .without ∧ ts.head? = some (.punct .dot) then .withoutDot
    else .word k

/-- The classes of a token, by those after it: one, or the two of `>>`. -/
def classes (quoted : Bool) (t : Tok) (ts : List Tok) : List Class :=
  match t with
  | .lower w => [lowerClass w ts]
  | .upper _ => [if ts.head? = some (.punct .colon) then .upperColon else .upper]
  | .wildcard => [.wildcard]
  | .keyword k => [.keyword k]
  | .int _ => [.int]
  | .float _ => [.float]
  | .str _ => [.str]
  | .strHead _ => [.strHead]
  | .strMid _ => [.strMid]
  | .strTail _ => [.strTail]
  | .format _ => [.format]
  | .punct .lbrace => [braceClass ts]
  | .punct .shr => [.firstHalf, .secondHalf]
  | .punct .dollar => [dollarClass quoted ts]
  | .punct p => [.punct p]

/-- Whether a `{` after these tokens, the last first, begins what a quote holds. -/
def beginsQuote : List Tok → Bool
  | .keyword .quote :: _ | .keyword .type :: .keyword .quote :: _ => true
  | .lower w :: .keyword .quote :: _ => w = Contextual.pattern.text ∨ w = Contextual.field.text
  | _ => false

/-- Whether each bracket open is inside a quote, the innermost first. A quote's `{` comes after
`quote`, or after `quote` and the word that says what it holds. -/
def quotes (before : List Tok) (t : Tok) (qs : List Bool) : List Bool :=
  match t with
  | .punct p =>
    if p.opens then (p = .lbrace && beginsQuote before || qs.head? = some true) :: qs
    else if p.closes then qs.tail else qs
  | _ => qs

/-- Gives each token its class. `before` holds the two tokens before it, the last first. -/
def classifyFrom : (before : List Tok) → (qs : List Bool) → List Placed → List Seen
  | _, _, [] => []
  | before, qs, t :: ts =>
    (classes (qs.head? = some true) t.tok (ts.map (·.tok))).map
        (fun c => { class_ := c, tok := t.tok, offset := t.offset, line := t.line })
      ++ classifyFrom (t.tok :: before.take 1) (quotes before t.tok qs) ts

/-- The tokens of a text as the parser reads them, and its end after the last. The end is at `eof`,
after so many characters and on such a line. -/
def classify (eof : Nat × Nat) (ts : List Placed) : List Seen :=
  classifyFrom [] [] ts ++ [{ class_ := .endOfFile, tok := .sep, offset := eof.1, line := eof.2 }]

end Stilt.Grammar
