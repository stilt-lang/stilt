import Stilt.Format.Render
import Stilt.Grammar.Parser

/-!
# The words of a source

`dress` turns the tree of a source text into one of `Word`s, which say what the formatter needs of
each token and no more: how the source writes it, and the comments and blank lines before it. The
lines on which the tokens stand are gone (syntax.format). Each token of the tree takes the next one
of the source, so that none can be missed.

Two forms are written as they are, so each becomes one word: a group of a macro's use
(macros.formatting), and a string with an interpolation that needs lines of its own.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## What stands between two tokens -/

/-- What the pieces between two tokens hold so far. -/
structure Between where
  pieces : List Piece := []
  trivia : Trivia := {}
  /-- Whether they are still on the line of the token before. -/
  sameLine : Bool := true
  /-- Whether the line holds a comment or a `;`, which make it no blank line. -/
  filled : Bool := false

/-- One more piece. A comment on the line of the token before ends that line. -/
def Between.add (b : Between) (p : Piece) : Between :=
  let b := { b with pieces := b.pieces ++ [p] }
  match p with
  | .newline =>
    let blank := !b.sameLine && !b.filled && b.trivia.lines.getLast? ≠ some .blank
    { b with
      trivia := if blank then { b.trivia with lines := b.trivia.lines ++ [.blank] } else b.trivia
      sameLine := false
      filled := false }
  | .comment w =>
    let w := '/' :: '/' :: w
    { b with
      trivia := if b.sameLine ∧ b.trivia = {} then { trailing := some w }
        else { b.trivia with lines := b.trivia.lines ++ [.comment w] }
      filled := true }
  | .token _ _ => { b with filled := true }
  | .blank _ => b

/-- Whether a piece only separates tokens. The formatter never writes a `;`. A doc comment is a line
of the declaration after it. -/
def separates : Piece → Bool
  | .comment w => (commentKind w).1 ≠ .doc
  | .token _ w => w = [';']
  | _ => true

/-- A token of the source, or a doc comment, with what comes before it. -/
structure Mark where
  offset : Nat
  text : Text
  before : List Piece := []
  trivia : Trivia := {}
  /-- Whether anything stands between it and the token before. -/
  apart : Bool := false
  number : Bool := false

/-- The marks of some pieces that `offset` characters come before, and what stands after the last.
-/
def marksFrom : (offset : Nat) → Between → List Piece → List Mark × Between
  | _, b, [] => ([], b)
  | o, b, p :: ps =>
    if separates p then marksFrom (o + p.text.length) (b.add p) ps
    else
      let number := match p with
        | .token (.int _) _ | .token (.float _) _ => true
        | _ => false
      let (ms, last) := marksFrom (o + p.text.length) {} ps
      (⟨o, p.text, b.pieces, b.trivia, !b.pieces.isEmpty, number⟩ :: ms, last)

/-- The marks of a source, and what stands after the last. -/
def marksOf (cs : Text) : List Mark × Between := marksFrom 0 { sameLine := false } (lex cs).1

/-! ## Words -/

/-- The word of a token, which `next` follows. -/
def Mark.word (m : Mark) (t : Tok) (next : Option Mark) : Word where
  tok := t
  text := m.text
  trivia := m.trivia
  apart := next.any fun n => n.apart && n.number

/-- The text of a mark, with what comes before it. -/
def Mark.full (m : Mark) : Text := m.before.flatMap Piece.text ++ m.text

/-- How many marks a token of the tree takes. A `;` is none, and the two halves of a `>>` share one.
-/
def takes (u : Seen) : Nat :=
  if isDoc u then u.docs.length else if u.tok = .sep ∨ u.class_ = .firstHalf then 0 else 1

/-- How many marks the tokens of a row take. -/
def takesIn (f : Forest Term Name Seen) : Nat := (f.yield.map takes).sum

/-! ## Runs written as they are -/

/-- The columns of some blanks: a tab counts for a level. -/
def columns (w : Text) : Nat := (w.map fun c => if c = '\t' then 2 else 1).sum

def isBlank (c : Char) : Bool := c = ' ' || c = '\t'

/-- The text of some pieces, but for the indentation of the lines after the first, which is what
they have more than `base`. The spaces that end a line go. `run` holds the blanks read since the
last piece, and `start` says whether they begin a line. -/
def reindented (base : Nat) : (start : Bool) → (run : Text) → List Piece → Text
  | _, _, [] => []
  | start, run, .blank c :: ps => reindented base start (run ++ [c]) ps
  | _, _, .newline :: ps => '\n' :: reindented base true [] ps
  | start, run, p :: ps =>
    (if start then List.replicate (columns run - base) ' ' else run)
      ++ p.text ++ reindented base false [] ps

/-- The indentation of the line that holds an offset. -/
def indentation (cs : Text) (o : Nat) : Nat :=
  columns (((cs.take o).reverse.takeWhile (· ≠ '\n')).reverse.takeWhile isBlank)

/-- Some tokens in a row, as the source writes them but for the indentation of their lines. -/
def groupWord (cs : Text) : List Mark → Word
  | [] => { tok := .wildcard, text := [] }
  | m :: ms =>
    { tok := .wildcard
      text := m.text ++ reindented (indentation cs m.offset) false []
        (ms.flatMap fun m => m.before ++ [.token .wildcard m.text])
      trivia := m.trivia }

/-- Whether a row of trees holds a form whose separators a line of its own needs: a block, a
`match`, or a `catch` with braces. -/
def needsLines : Forest Term Name Seen → Bool
  | .nil => false
  | .leaf t _ r => t = .keyword .match || t = .armsBrace || needsLines r
  | .node n k r => n = .block || needsLines k || needsLines r

/-- The row up to the end of a string literal, if the row holds it. -/
def upToTail : Forest Term Name Seen → Option (Forest Term Name Seen)
  | .nil => none
  | .leaf t u r => if t = .strTail then some (.leaf t u .nil) else (upToTail r).map (.leaf t u ·)
  | .node n k r => (upToTail r).map (.node n k ·)

/-- Whether a token begins a string literal that is written as it is. -/
def verbatim (t : Term) (r : Forest Term Name Seen) : Option Nat :=
  if t = .strHead then
    match upToTail r with
    | some inner => if needsLines inner then some (takesIn inner) else none
    | none => none
  else none

/-- The tree of a source's words, which takes the marks of its tokens, and the marks that are left.
`skip` leaves out the rest of a string literal that is one word. -/
def dress (cs : Text) : (skip : Bool) → Forest Term Name Seen → List Mark →
    Forest Term Name Word × List Mark
  | _, .nil, ms => (.nil, ms)
  | true, .leaf t _ r, ms => dress cs (t ≠ .strTail) r ms
  | true, .node _ _ r, ms => dress cs true r ms
  | false, .leaf t u r, ms =>
    if isDoc u then
      let d := dress cs false r (ms.drop u.docs.length)
      ((ms.take u.docs.length).foldr (fun m r => .leaf .doc (m.word u.tok none) r) d.1, d.2)
    else if u.tok = .sep ∨ t = .sep ∨ t = .endOfFile then
      let d := dress cs false r ms
      (.leaf t { tok := .sep, text := [] } d.1, d.2)
    else match ms with
      | [] => (.nil, [])
      | m :: ms =>
        if u.class_ = .firstHalf ∧ m.text = ['>', '>'] then
          let half := { m with text := ['>'], before := [], trivia := {} }
          let d := dress cs false r (half :: ms)
          (.leaf t ({ m with text := ['>'] }.word u.tok none) d.1, d.2)
        else match verbatim t r with
          | some n =>
            let d := dress cs true r (ms.drop n)
            (.leaf .str { tok := .str [], text := m.text ++ (ms.take n).flatMap Mark.full
                          trivia := m.trivia } d.1, d.2)
          | none =>
            let d := dress cs false r ms
            (.leaf t (m.word u.tok ms.head?) d.1, d.2)
  | false, .node n k r, ms =>
    if n = .paren ∨ n = .bracket ∨ n = .brace then
      let d := dress cs false r (ms.drop (takesIn k))
      (.node n (.leaf .token (groupWord cs (ms.take (takesIn k))) .nil) d.1, d.2)
    else
      let d := dress cs false k ms
      let e := dress cs false r d.2
      (.node n d.1 e.1, e.2)

end Stilt.Format
