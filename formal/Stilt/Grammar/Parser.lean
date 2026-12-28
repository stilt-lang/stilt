import Stilt.Grammar.FirstError
import Stilt.Grammar.TreeForm.Exprs

/-!
# The parser of a file

`parseFile` reads a text's tokens and its tree, or its first error. `printFile` writes
the tree as `parse --sexp` prints a module.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- An error, with how many characters and how many newlines come before it. -/
structure Error where
  code : String
  offset : Nat
  line : Nat
  deriving DecidableEq, Repr

/-- The tree of a file, or its first error. -/
inductive Parsed where
  | tree (f : Forest Term Name Seen)
  | error (e : Error)

/-- The first of some errors, by its place in the text (syntax.first-error). -/
def earliest : Error → List Error → Error
  | e, [] => e
  | e, e' :: es => if e'.offset < e.offset then earliest e' es else earliest e es

def lineOf (cs : Text) (offset : Nat) : Nat := (cs.take offset).count '\n' + 1

/-- The lexical error of a text, if there is one. -/
def lexicalErrors (cs : Text) : List Error :=
  match (lex cs).2 with
  | none => []
  | some f => [⟨f.kind.code, f.offset, lineOf cs f.offset⟩]

/-- The grammar error of a text, at the first token that can't go on. A text that a lexical error
ends has none at its end (syntax.lexical-errors). -/
def grammarErrors (cs : Text) (answer : Grammar.Answer Term Name Seen) : List Error :=
  match answer with
  | .tree _ => []
  | .error rest =>
    if (lex cs).2.isSome ∧ rest.all (·.class_ = .endOfFile) then []
    else match rest with
      | [] => []
      | u :: _ => [⟨"E0100", u.offset, u.line⟩]

/-! ## The examples and properties of doc comments -/

/-- An example or a property that a doc line holds: whether it is an example, how many characters
of the comment's text come before its expression, and the expression's text
(syntax.doc-examples). -/
def example? (w : Text) : Option (Bool × Nat × Text) :=
  let spaces := (w.takeWhile (· = ' ')).length
  let v := w.drop spaces
  if (text% "ex:").isPrefixOf v then some (true, spaces + 3, unmarked (w.drop (spaces + 3)))
  else if (text% "prop:").isPrefixOf v then some (false, spaces + 5, unmarked (w.drop (spaces + 5)))
  else none

/-- Parses a text as a whole expression. The end of the text is no token of an expression, so the
parser reads the tokens before it. -/
def parseExample (cs : Text) : Grammar.Answer Term Name Seen × List Seen :=
  let ts := before (lex cs).2 (placed cs)
  let us := classify (endOfFile ts) (grammarTokens ts)
  (parseTokens (.expr .fallback false) us.dropLast, us.drop (us.length - 1))

/-- The errors of a doc comment's example, whose text begins after the comment's `///`. -/
def exampleErrors (d : DocComment) : List Error :=
  match example? d.text with
  | none => []
  | some (_, skipped, w) =>
    let (answer, eof) := parseExample w
    let answer := match answer with
      | .error rest => .error (rest ++ eof)
      | .tree f => .tree f
    (lexicalErrors w ++ grammarErrors w answer).map fun e =>
      ⟨e.code, d.offset + 3 + skipped + e.offset, d.line⟩

/-- Parses a file's text. A file that nests too deep isn't parsed. -/
def parseFile (cs : Text) : Parsed :=
  match tooDeep (before (lex cs).2 (placed cs)) with
  | some t => .error ⟨"E0008", t.offset, t.line⟩
  | none =>
    let answer := parseTokens .file (read cs)
    let docs := (docComments 0 1 (lex cs).1).filter fun d =>
      (lex cs).2.all fun f => d.offset < f.offset
    match lexicalErrors cs ++ grammarErrors cs answer ++ docs.flatMap exampleErrors, answer with
    | e :: es, _ => .error (earliest e es)
    | [], .tree f => .tree f
    | [], .error rest => .error ⟨"E0100", rest.length, 1⟩

/-- A doc line's tree: its text, or its example or property. -/
def docLine (w : Text) : Sx :=
  match example? w with
  | none => .str w
  | some (ex, _, e) =>
    match (parseExample e).1 with
    | .tree f => .tagged (if ex then "ex" else "prop")
        (treeOf .str (.expr .fallback false) (itemsOf .str f))
    | .error _ => .str w

/-- The line that `parse --sexp` prints for a module. -/
def printFile (f : Forest Term Name Seen) : Text :=
  ((treeOf docLine .file (itemsOf docLine f)).map Sx.write).flatten

end Stilt.Grammar
