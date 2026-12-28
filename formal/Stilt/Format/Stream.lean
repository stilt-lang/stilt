import Stilt.Lexical.Lexer

/-!
# What the formatter lays out

A formatted file is a row of tokens with a gap before each. The walk of a syntax tree gives a
`Doc`: the tokens in order, what each gap may hold, and the groups, which go on one line when they
fit (syntax.format.line-width). `Doc.items` flattens it to the row that `Stilt.Format.Render` lays
out.

A token of a `Doc` is a `Word`: what it says, how the source writes it, and the comments and blank
lines before it. Where it stands in the source is no part of it, so nothing laid out from a `Doc`
can depend on where the source broke its lines (syntax.format).
-/

namespace Stilt.Format

open Stilt.Lexical

/-! ## Tokens and what comes before them -/

/-- A line between two tokens that holds no code. -/
inductive Line where
  /-- One or more blank lines, which are written as one. -/
  | blank
  /-- A comment alone on its line, with its `//`. -/
  | comment (text : Text)
  deriving DecidableEq, Repr

/-- What stands before a token besides spaces and line breaks. -/
structure Trivia where
  /-- A comment that ends the line of the token before. -/
  trailing : Option Text := none
  /-- The lines between that line and the token's. -/
  lines : List Line := []
  deriving DecidableEq, Repr

/-- Whether a comment stands before a token. It ends its line, so the line breaks there. -/
def Trivia.comments (t : Trivia) : Bool :=
  t.trailing.isSome || t.lines.any fun | .comment _ => true | .blank => false

/-- The lines before a token, that of a comment before them included. -/
def Trivia.all (t : Trivia) : List Line := (t.trailing.map Line.comment).toList ++ t.lines

/-- A token as the formatter reads it. -/
structure Word where
  tok : Tok
  /-- How the source writes it. -/
  text : Text
  trivia : Trivia := {}
  /-- Whether spaces separate a `-` from the number after it, which makes it a negation, and no part
  of the literal (numbers.negative-literals). -/
  apart : Bool := false
  deriving DecidableEq, Repr

/-- Whether a word is a comma that may be left out: no comment comes before it. -/
def Word.mayGo (w : Word) : Bool := w.text = [','] && !w.trivia.comments

/-! ## Spaces -/

/-- What a token does, as far as the spaces around it go. -/
inductive Kind where
  /-- A name, a literal or another atom. -/
  | word
  /-- An integer literal, after which the `.` of a numbered field keeps its space, since `1 .0`
  reads a field where `1.0` reads a float (lexical.digits-after-dot). -/
  | number
  /-- A keyword or a binary operator. -/
  | spaced
  /-- A `(` or a `[` that groups or begins a list. -/
  | opens
  /-- A `(` or a `[` written against what it applies to. -/
  | tight
  | closes
  | brace | braceClose
  /-- The braces of a row and of a function type's limits. -/
  | rowOpen | rowClose
  | comma | colon
  | dot
  /-- The `.` of a numbered field, as in `t.0`. -/
  | dotNumber
  /-- The `.` that begins a key path. -/
  | keyDot
  /-- The `.` of a field, or of a key path, whose number is in another base than ten, as in `t. 0xa`:
  digits that follow a `.` directly are decimal (lexical.digits-after-dot). -/
  | dotBased | keyDotBased
  /-- A prefix `-` or `!`, or a splice's `$`. -/
  | «prefix»
  /-- A `-` that the source separates from the number after it. -/
  | spacedPrefix
  | range
  /-- A `..` written against what it spreads, or the name that it binds. -/
  | rest
  | angleOpen | angleClose
  /-- The `|`s around a closure's parameters. -/
  | barOpen | barClose
  /-- The parts of an interpolated string, and a format spec. -/
  | strOpen | strMid | strClose | format
  deriving DecidableEq, Repr

namespace Kind

/-- The kinds that no space follows. -/
def noneAfter : Kind → Bool
  | opens | tight | rowOpen | dot | dotNumber | keyDot | «prefix» | range | rest | angleOpen
  | barOpen | strOpen | strMid => true
  | _ => false

/-- The kinds that no space comes before. -/
def noneBefore : Kind → Bool
  | tight | closes | rowClose | comma | colon | dot | dotNumber | dotBased | range | angleOpen
  | angleClose
  | barClose | strMid | strClose | format => true
  | _ => false

/-- The kinds that stand where a word could, which a space keeps apart. -/
def wordish : Kind → Bool
  | word | number | closes | braceClose | rowClose | angleClose | strOpen | strClose | format =>
    true
  | _ => false

/-- Whether one space goes between a token of the kind `a` and one of the kind `b` after it, on one
line. A side that wants no space wins over one that wants it. -/
def space (a b : Kind) : Bool :=
  match a, b with
  | brace, braceClose => false
  | number, dotNumber | number, dotBased => true
  | _, _ =>
    !a.noneAfter && !b.noneBefore
      && (a matches spaced | spacedPrefix | comma | colon | brace | barClose | dotBased | keyDotBased
        || b matches spaced | brace | braceClose | rowOpen
        || a.wordish && b.wordish)

end Kind

/-! ## Gaps, groups and tokens -/

/-- When the gap before a token holds a line break. A comment in the gap always ends its line. -/
inductive Break where
  | never
  /-- Where the innermost group around the gap doesn't go on one line and what follows, up to the
  next gap, doesn't fit on the rest of the line: the gaps of a list of literals. -/
  | fill
  /-- Where the innermost group around the gap doesn't go on one line. -/
  | soft
  | always
  deriving DecidableEq, Repr

def Break.rank : Break → Nat
  | never => 0 | fill => 1 | soft => 2 | always => 3

/-- The one of two that breaks more. -/
def Break.max (a b : Break) : Break := if a.rank < b.rank then b else a

/-- How a token takes part in indentation. -/
inductive Role where
  | plain
  /-- A bracket that indents the lines after it by one level more than its own line. -/
  | opens
  /-- The `{` of a block, a `match` or an impl, which indents the lines after it by one level more
  than the statement whose head it ends. -/
  | body
  | closes
  deriving DecidableEq, Repr

/-- What a token begins, when it begins a line. -/
inductive Start where
  /-- An element of the innermost bracket around it: a statement, an arm, an argument. -/
  | element
  /-- More of an element, a level in. -/
  | more
  /-- More of the head of a control construct, two levels in, so that the body isn't mistaken for a
  part of it. -/
  | head
  deriving DecidableEq, Repr

/-- A run of tokens that goes on one line when it fits. -/
structure Group where
  /-- Whether the group decides the gap before its first token, which is then part of it. -/
  owned : Bool
  /-- How many tokens it has. -/
  size : Nat
  /-- The tokens of the group before the one that ends its start, which stays on the line even when
  the group doesn't fit: the `{` of a closure's block, or the `(` of the last call of a chain. -/
  hug : Option Nat
  /-- How many tokens after the group go on its line when it does, such as a return type after a
  list of parameters. -/
  tied : Nat
  deriving DecidableEq, Repr

/-- A token to write. -/
structure Token where
  text : Text
  kind : Kind
  role : Role := .plain
  trivia : Trivia := {}
  /-- Whether it is the comma at the end of a list, written only where the line breaks after it. -/
  optional : Bool := false
  /-- Whether a space comes before it, when its kind doesn't say. -/
  spaced : Option Bool := none
  deriving DecidableEq, Repr

/-- Whether the token may be left out: a comma at the end of a list, with no comment before it. -/
def Token.mayGo (t : Token) : Bool := t.optional && t.text = [','] && !t.trivia.comments

/-- What the walk of a tree gives. -/
inductive Doc where
  | nil
  | tok (p : Token)
  | append (a b : Doc)
  /-- The gap before the next token breaks at least so. -/
  | gap (b : Break)
  /-- The next token begins an element. -/
  | element
  /-- Tokens whose gaps never break. -/
  | flat (d : Doc)
  /-- The head of a control construct. -/
  | head (d : Doc)
  | group (owned : Bool) (hug : Option Nat) (tied : Nat) (d : Doc)
  deriving DecidableEq, Repr

namespace Doc

instance : Append Doc := ⟨append⟩
instance : Inhabited Doc := ⟨nil⟩

/-- Rows in order. -/
def all (ds : List Doc) : Doc := ds.foldr (· ++ ·) nil

/-- The tokens. -/
def tokens : Doc → List Token
  | nil | gap _ | element => []
  | tok p => [p]
  | append a b => a.tokens ++ b.tokens
  | flat d | head d | group _ _ _ d => d.tokens

/-- How many tokens there are. -/
def size : Doc → Nat
  | nil | gap _ | element => 0
  | tok _ => 1
  | append a b => a.size + b.size
  | flat d | head d | group _ _ _ d => d.size

theorem size_eq (d : Doc) : d.size = d.tokens.length := by
  induction d <;> simp_all [size, tokens]

end Doc

/-- A token of the row, with the gap before it. -/
structure Item where
  token : Token
  /-- Whether a space goes before it when no line break does. -/
  space : Bool := false
  brk : Break := .never
  start : Start := .element
  /-- The groups that begin with it, the outermost first. -/
  groups : List Group := []
  deriving DecidableEq, Repr

/-- Where the flattening of a `Doc` is. -/
structure Pen where
  /-- The kind of the last token. -/
  last : Option Kind := none
  /-- What has been asked of the next gap, and of the next token. -/
  brk : Break := .never
  element : Bool := false
  groups : List Group := []
  /-- Whether gaps never break here. -/
  flat : Bool := false
  /-- In the head of a control construct, how many of its brackets are open. -/
  deep : Option Nat := none

namespace Doc

/-- The item of a token. -/
def Pen.item (s : Pen) (p : Token) : Item where
  token := p
  space := p.spaced.getD (s.last.any (·.space p.kind))
  brk := s.brk
  start := if s.element then .element else if s.deep = some 0 then .head else .more
  groups := s.groups

/-- The pen after a token. -/
def Pen.after (s : Pen) (p : Token) : Pen where
  last := some p.kind
  flat := s.flat
  deep := s.deep.map fun n =>
    match p.role with
    | .opens | .body => n + 1
    | .closes => n - 1
    | _ => n

/-- The row of a `Doc`, and the pen after it. -/
def items : Doc → Pen → List Item × Pen
  | nil, s => ([], s)
  | tok p, s => ([Pen.item s p], Pen.after s p)
  | append a b, s =>
    let (is, s) := a.items s
    let (js, s) := b.items s
    (is ++ js, s)
  | gap b, s => ([], { s with brk := if s.flat then s.brk else s.brk.max b })
  | element, s => ([], { s with element := true })
  | flat d, s =>
    let (is, t) := d.items { s with flat := true }
    (is, { t with flat := s.flat })
  | head d, s =>
    let (is, t) := d.items { s with deep := some 0 }
    (is, { t with deep := s.deep })
  | group owned hug tied d, s =>
    d.items { s with groups := s.groups ++ [⟨owned, d.size, hug, tied⟩] }

/-- Flattening writes every token once, in order. -/
theorem items_tokens (d : Doc) : ∀ s, (d.items s).1.map (·.token) = d.tokens := by
  induction d <;> intro s <;> simp_all [items, tokens, Pen.item]

end Doc

end Stilt.Format
