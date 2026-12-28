import Stilt.Grammar.Parser
import Stilt.Lexical.Lines
import Stilt.Recovery.Parts

/-!
# A file in parts

`Stilt.Recovery.Parts` says how a file with a syntax error is read a part at a time, for any
lexer and any parser of a part. `textReader` gives it those of this model, so that
`fileErrors` is every syntax error of a text, one for each part that has one
(errors.part-reports).
-/

namespace Stilt.Grammar

open Stilt.Lexical Stilt.Recovery

/-! ## The text by lines -/

/-- The text after its first `n` newlines. -/
def dropLines : (n : Nat) → Text → Text
  | 0, cs => cs
  | n + 1, cs => dropLines n ((cs.dropWhile (· != '\n')).drop 1)

/-- The text from the start of a line, the first of which is the line 1. -/
def fromLine (cs : Text) (n : Nat) : Text := dropLines (n - 1) cs

/-- How many characters come before a line. -/
def lineStart (cs : Text) (n : Nat) : Nat := cs.length - (fromLine cs n).length

def lineText (cs : Text) (n : Nat) : Text := (fromLine cs n).takeWhile (· != '\n')

/-- The keywords that begin a part (errors.parts). -/
def partWords : List Keyword :=
  [.use, .impl, .pub, .extern, .fn, .type, .trait, .const, .test, .syntax, .effect, .macro]

/-- Whether a line starts, in its first column, with a word that begins a part of Stilt
(errors.resuming). `use` follows `meta` after blanks. -/
def beginsPart (line : Text) : Bool :=
  partWords.any (startsWord line ·.text)
    || startsWord line Contextual.meta.text
      && (let rest := line.drop 4
          let after := rest.dropWhile fun c => c == ' ' || c == '\t'
          after ≠ rest && startsWord after Keyword.use.text)

/-- The first of the lines of doc comments right above a line, or that line. -/
def docsAbove (cs : Text) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => if isDocLine (lineText cs (n + 1)) then docsAbove cs (n + 1) else n + 2

/-! ## The tokens of a part -/

/-- The words that another language begins a declaration with, before a name (syntax.parts). -/
def foreignWords : List Text :=
  [text% "def", text% "func", text% "function", text% "fun", text% "struct", text% "class",
    text% "enum", text% "interface", text% "protocol", text% "extension"]

/-- What cutting a file sees of a token, given those after it (syntax.parts). -/
def kindOf (u : Seen) (next : List Seen) : Kind :=
  let named : Bool := match next.head? with
    | some v => match v.tok with
      | .lower _ | .upper _ => true
      | _ => false
    | none => false
  let before (k : Keyword) : Bool := next.head?.map (·.tok) = some (.keyword k)
  if isDoc u then .doc
  else match u.tok with
  | .punct .semi => .sep
  | .punct p => if p.opens then .opens else if p.closes then .closes else .other
  | .keyword k =>
    if k ∈ partWords then .begins
    else if (k = .let ∨ k = .var) ∧ named ∨ k = .async ∧ before .fn then .foreign
    else .other
  | .lower w =>
    if w = Contextual.meta.text ∧ before .use then .begins
    else if w ∈ foreignWords ∧ named ∨ w = text% "mutating" ∧ before .fn then .foreign
    else .other
  | _ => .other

/-- What the parser reads of a token: the token, and the end of the file after its last one. A file
that a lexical error ends has no such end. -/
structure Word where
  seen : Seen
  stop : Option Seen := none
  deriving DecidableEq, Repr

/-- The tokens of a text as the parser reads them, up to its first lexical error, when `o`
characters come before the text and it starts on the line `l`. The end of the file is the last. -/
def readFrom (o l : Nat) (cs : Text) : List Seen :=
  let fault := (lex cs).2.map fun f => { f with offset := o + f.offset }
  let ts := Lexical.before fault (place o l (lex cs).1)
  let ds := (docComments o l (lex cs).1).filter fun d => fault.all fun f => d.offset < f.offset
  let us := classify (if ts = [] then (o, l) else endOfFile ts) (grammarTokens ts)
  let rs := runs ts ds
  merge ts (rs.length + us.length) rs us

/-- The tokens of a part's lexing. `start` says whether a character begins a line. -/
def wordsOf (start : Nat → Bool) (stop : Option Seen) : List Seen → List (Token Word)
  | [] => []
  | u :: us =>
    { kind := kindOf u us
      line := u.line
      first := start u.offset
      val := { seen := u, stop := if us = [] then stop else none } } :: wordsOf start stop us

/-- The tokens of a text from a line on, and the line of the lexical error that ends them
(errors.parts). -/
def lexFrom (cs : Text) (n : Nat) : List (Token Word) × Option Nat :=
  let w := fromLine cs n
  let o := lineStart cs n
  let us := readFrom o n w
  let fault := (lex w).2
  let start (i : Nat) := i = o || w[i - o - 1]? = some '\n'
  (wordsOf start (if fault.isNone then us.getLast? else none) us.dropLast,
    fault.map fun f => n + (w.take f.offset).count '\n')

/-- The grammar error of a part, parsed alone as a file (syntax.parts). A part that ends at a
separator could end there, and one that a lexical error ends has no error at its end
(syntax.lexical-errors), so neither has an end of its own. -/
def partError (p : List (Token Word)) : Option Seen :=
  match parseTokens .file (p.map (·.val.seen) ++ (p.getLast?.bind (·.val.stop)).toList) with
  | .error (u :: _) => some u
  | _ => none

/-- The lexer and the parser of a text's parts. -/
def textReader (cs : Text) : Reader Word where
  last := cs.count '\n' + 1
  lex n := lexFrom cs (max n 1)
  parse p := (partError p).map (·.line)
  begins n := beginsPart (lineText cs n)
  docs := docsAbove cs

/-! ## The errors of a file -/

/-- Where a part starts: at its first token, or at the lexical error when it has none. -/
def partStart (cs : Text) (p : Part Word) : Nat :=
  match p.tokens, p.breaks with
  | t :: _, _ => t.val.seen.offset
  | [], some b =>
    let o := lineStart cs b.line
    o + ((lex (fromLine cs b.line)).2.map (·.offset)).getD 0
  | [], none => 0

/-- Where a part breaks, on the line that its reading gives (errors.breaks). No token holds a
newline, so the text from the line of the part's start has the part's tokens. -/
def breakError (cs : Text) (p : Part Word) : List Error :=
  match p.breaks with
  | none => []
  | some b =>
    let start := partStart cs p
    let first := (p.tokens.head?.map (·.line)).getD b.line
    if b.lexical then
      match (lex (fromLine cs first)).2 with
      | none => []
      | some f => [⟨f.kind.code, lineStart cs first + f.offset, b.line⟩]
    else
      let ts := (lexFrom cs first).1.filter fun t => start ≤ t.val.seen.offset && t.line ≤ b.line
      ((partError ts).map fun u => (⟨"E0100", u.offset, u.line⟩ : Error)).toList

/-- The first syntax error of each part that has one, in order (errors.part-reports): where it
breaks, or an earlier error of an example or a property in its doc comments. `stop` is where the
text of the part ends. -/
def partErrors (cs : Text) : List (Part Word) → List Error
  | [] => []
  | p :: ps =>
    let start := partStart cs p
    let stop := match ps with
      | [] => cs.length
      | q :: _ => partStart cs q
    let first := (p.tokens.head?.map (·.line)).getD 1
    let docs := (docComments (lineStart cs first) first (lex (fromLine cs first)).1).filter
      fun d => start ≤ d.offset && d.offset < stop
    let es := breakError cs p ++ (docs.flatMap exampleErrors).filter fun e =>
      start ≤ e.offset && e.offset < stop
    let rest := partErrors cs ps
    match es with
    | [] => rest
    | e :: es => earliest e es :: rest

/-- The syntax errors of a text (errors.parts, errors.part-reports). A text that nests too deep is
not read in parts (lexical.nesting). -/
def fileErrors (cs : Text) : List Error :=
  match tooDeep (Lexical.before (lex cs).2 (placed cs)) with
  | some t => [⟨"E0008", t.offset, t.line⟩]
  | none => partErrors cs ((textReader cs).read 1)

/-- Each function with a mistake has its error, and reading resumes at the declaration after one
that leaves a bracket open, whose doc comment is the error there. -/
example : (fileErrors (text% "fn f( {}\nfn g() { 1 + }\nfn h() {}")).map (·.line) = [1, 2]
    ∧ (fileErrors (text% "fn f() {\n  let x = 1\n\n/// g\nfn g() {}\n")).map (·.line) = [4]
    ∧ (fileErrors (text% "fn f() { `\nfn g() { ` }")).map (·.code) = ["E0002", "E0002"]
    ∧ fileErrors (text% "fn f() {}\nstruct S\nfn g() {}") = [⟨"E0100", 10, 2⟩] := by
  decide +kernel

/-- A doc comment after a declaration begins the part of the declaration below it, whose own
error isn't reported then (syntax.inserted-token-positions, errors.part-reports). -/
example : fileErrors (text% "fn f() {} /// A.\nfn g() { 1 + }") = [⟨"E0100", 10, 1⟩]
    ∧ (fileErrors (text% "fn f() { 1 + } /// A.\nfn g() {}")).map (·.offset) = [13, 15] := by
  decide +kernel

end Stilt.Grammar
