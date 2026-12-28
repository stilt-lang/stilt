import Stilt.Lexical.Words
import Stilt.Lexical.Punct
import Stilt.Lexical.Munch
import Stilt.Lexical.Escapes
import Stilt.Lexical.Specs

/-!
# The lexer

Turns a source text into pieces: tokens, and the blanks, newlines and comments
between them. It reads one piece at a time, with a stack of the interpolations that
are open, and stops at the first lexical error. `Stilt.Lexical.Rules` gives the rules
it follows, apart from how it follows them.

The text is the one that `Stilt.Lexical.Source` reads from a file's bytes, so it holds
no `\r`.
-/

namespace Stilt.Lexical

/-- A token. A literal's text is what it stands for: a number's digits without their `_`, and a
string's text with its escapes read. -/
inductive Tok where
  /-- An identifier whose first letter is lowercase, a contextual keyword or a primitive type name
  among them. -/
  | lower (name : Text)
  /-- An identifier whose first letter is uppercase. -/
  | upper (name : Text)
  | wildcard
  | keyword (k : Keyword)
  | int (digits : Text)
  | float (digits : Text)
  /-- A string literal with no interpolation. -/
  | str (text : Text)
  /-- A string literal's text before its first interpolation. -/
  | strHead (text : Text)
  /-- The text between two interpolations. -/
  | strMid (text : Text)
  /-- The text after the last interpolation. -/
  | strTail (text : Text)
  /-- The format spec that ends an interpolation. -/
  | format (spec : Spec)
  | punct (p : Punct)
  deriving DecidableEq, Repr

/-- A piece of the source: a token, or what stands between two. -/
inductive Piece where
  | blank (c : Char)
  | newline
  /-- A comment, by its text after `//`. -/
  | comment (text : Text)
  /-- A token, and how the source writes it. -/
  | token (t : Tok) (source : Text)
  deriving DecidableEq, Repr

/-- The source text of a piece. -/
def Piece.text : Piece → Text
  | blank c => [c]
  | newline => ['\n']
  | comment w => '/' :: '/' :: w
  | token _ w => w

/-- The lexical errors that a file's text can hold. E0001 is `Stilt.Lexical.Source`'s, and E0008
is `Stilt.Lexical.Nesting`'s. -/
inductive ErrorKind where
  | unexpectedCharacter | noLetter | malformedNumber | unterminatedString | invalidEscape
  | malformedSpec
  deriving DecidableEq, Repr

def ErrorKind.code : ErrorKind → String
  | unexpectedCharacter => "E0002" | noLetter => "E0003" | malformedNumber => "E0004"
  | unterminatedString => "E0005" | invalidEscape => "E0006" | malformedSpec => "E0007"

/-- A lexical error, and how many characters of the text come before it. -/
structure Fault where
  kind : ErrorKind
  offset : Nat
  deriving DecidableEq, Repr

/-- An open interpolation: how many brackets are open inside it, and how many characters come
before its string's opening quote. -/
structure Interpolation where
  depth : Nat
  quote : Nat
  deriving DecidableEq, Repr

/-- What the lexer knows between two pieces. -/
structure State where
  /-- How many characters it has read. -/
  offset : Nat := 0
  /-- The interpolations open, the innermost first. -/
  opened : List Interpolation := []
  /-- Whether the last piece is the token `.`. -/
  afterDot : Bool := false
  deriving DecidableEq, Repr

namespace State

/-- The state after `n` characters that change nothing else. -/
def past (s : State) (n : Nat) : State := { s with offset := s.offset + n, afterDot := false }

/-- Whether the lexer is directly inside an interpolation, in none of its brackets. There, `:`
begins a format spec, and `}` ends the interpolation. -/
def atInterpolation (s : State) : Bool :=
  match s.opened with
  | [] => false
  | i :: _ => i.depth == 0

/-- The state after a token `p`, which may open or close a bracket of the innermost
interpolation. -/
def punct (s : State) (p : Punct) : State where
  offset := s.offset + p.text.length
  opened := match s.opened with
    | [] => []
    | i :: is =>
      if p.opens then { i with depth := i.depth + 1 } :: is
      else if p.closes then { i with depth := i.depth - 1 } :: is
      else i :: is
  afterDot := p = .dot

/-- Where an unterminated string literal is reported, when the literal whose quote is at `quote`
is one that the line leaves open: at the first such quote, that of the outermost literal. -/
def firstQuote (s : State) (quote : Nat) : Nat :=
  match s.opened.getLast? with
  | none => quote
  | some i => i.quote

end State

/-- The token that a word is, unless it has no letter. -/
def wordTok (w : Text) : Option Tok :=
  match Word.of w with
  | .wildcard => some .wildcard
  | .keyword k => some (.keyword k)
  | .upper => some (.upper w)
  | .lower => some (.lower w)
  | .noLetter => none

/-- The token that a number literal is, its `_` left out. -/
def numberTok (k : NumberKind) (w : Text) : Tok :=
  match k with
  | .int => .int (w.filter (· != '_'))
  | .float => .float (w.filter (· != '_'))

/-- A step of the lexer: a piece and the state after it, or an error. -/
abbrev Step := Except Fault (Piece × State)

def readWord (s : State) (cs : Text) : Step :=
  let w := cs.takeWhile isWordChar
  match wordTok w with
  | some t => .ok (.token t w, s.past w.length)
  | none => .error ⟨.noLetter, s.offset⟩

def readDigits (s : State) (cs : Text) : Step :=
  if s.afterDot then
    match readIndex cs with
    | .ok n => .ok (.token (numberTok .int (cs.take n)) (cs.take n), s.past n)
    | .error i => .error ⟨.malformedNumber, s.offset + i⟩
  else
    match readNumber cs with
    | .ok (k, n) => .ok (.token (numberTok k (cs.take n)) (cs.take n), s.past n)
    | .error i => .error ⟨.malformedNumber, s.offset + i⟩

/-- Reads the text of a string literal, which `first` says is its first part, after the
character `c`: a quote, or the `}` of an interpolation. The literal's own quote is at `quote`, and
`s` is the state around the literal. -/
def readString (s : State) (first : Bool) (quote : Nat) (c : Char) (cs : Text) : Step :=
  let r := scan 0 cs
  let w := cs.take r.length
  match r.stop with
  | .quote =>
    .ok (.token (if first then .str r.text else .strTail r.text) (c :: w ++ ['"']),
      s.past (r.length + 2))
  | .brace =>
    .ok (.token (if first then .strHead r.text else .strMid r.text) (c :: w ++ ['{']),
      { s.past (r.length + 2) with opened := ⟨0, quote⟩ :: s.opened })
  | .doubleBrace | .badEscape => .error ⟨.invalidEscape, s.offset + r.length + 1⟩
  | .endOfLine => .error ⟨.unterminatedString, s.firstQuote quote⟩

/-- A character of a format spec's text: any but the `}` that ends it and a newline. -/
def isSpecChar (c : Char) : Bool := c != '}' && c != '\n'

/-- Reads a format spec, after its `:`. -/
def readSpec (s : State) (cs : Text) : Step :=
  let w := cs.takeWhile isSpecChar
  if (cs.dropWhile isSpecChar).head? = some '}' then
    match Spec.read w with
    | some spec => .ok (.token (.format spec) (':' :: w), s.past (w.length + 1))
    | none => .error ⟨.malformedSpec, s.offset⟩
  else .error ⟨.unterminatedString, s.firstQuote s.offset⟩

def readPunct (s : State) (cs : Text) : Step :=
  match Punct.munch cs with
  | some p => .ok (.token (.punct p) p.text, s.punct p)
  | none => .error ⟨.unexpectedCharacter, s.offset⟩

/-- Reads the piece that begins with `c`, where `cs` is the text after `c`. -/
def next (s : State) (c : Char) (cs : Text) : Step :=
  if c = ' ' ∨ c = '\t' then .ok (.blank c, s.past 1)
  else if c = '\n' then
    if s.opened = [] then .ok (.newline, s.past 1)
    else .error ⟨.unterminatedString, s.firstQuote s.offset⟩
  else if c = '/' ∧ cs.head? = some '/' then
    let w := cs.tail.takeWhile (· != '\n')
    .ok (.comment w, s.past (w.length + 2))
  else if isWordStart c then readWord s (c :: cs)
  else if c.isDigit then readDigits s (c :: cs)
  else if c = '"' then readString s true s.offset c cs
  else match s.opened with
    | [] => readPunct s (c :: cs)
    | i :: is =>
      if i.depth = 0 ∧ c = ':' then readSpec s cs
      else if i.depth = 0 ∧ c = '}' then readString { s with opened := is } false i.quote c cs
      else readPunct s (c :: cs)

/-- Reads pieces until the end of the text or the first lexical error. Each piece takes a
character at least, so `fuel` pieces are enough for a text of `fuel` characters. -/
def run : (fuel : Nat) → State → Text → List Piece × Option Fault
  | _, s, [] =>
    ([], if s.opened = [] then none else some ⟨.unterminatedString, s.firstQuote s.offset⟩)
  | 0, _, _ :: _ => ([], none)
  | n + 1, s, c :: cs =>
    match next s c cs with
    | .error f => ([], some f)
    | .ok (p, s') =>
      let (ps, f) := run n s' ((c :: cs).drop p.text.length)
      (p :: ps, f)

/-- The pieces of a source text, up to the end or to its first lexical error, and that error. -/
def lex (cs : Text) : List Piece × Option Fault := run cs.length {} cs

/-- The tokens among some pieces. -/
def tokens (ps : List Piece) : List Tok :=
  ps.filterMap fun
    | .token t _ => some t
    | _ => none

end Stilt.Lexical
