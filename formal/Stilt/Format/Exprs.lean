import Stilt.Format.Decls

/-!
# The walk of blocks and expressions
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## Blocks and statements -/

/-- A block's three layouts: where it follows the head of a construct, where it opens on the line on
which the expression before it ends, and where it is a branch. A block of one statement goes on one
line when that fits. A statement that begins with a `.` or a `|` would go on with the one before it,
and is in parentheses. -/
def block (ks : List Kid) : Form :=
  match ends? ks with
  | some (o, inner, c) =>
    let ds := (forms inner).mapIdx fun i f => if i = 0 then f.doc else f.shape.wrapped.getD f.doc
    { doc := braces true true o.asBody ds c
      shape := { fallback := some (braces true true (o.as .brace) ds c)
                 branch := some (braces true false o.asBody ds c) } }
  | none => row ks

/-- A `Doc` whose first token has nothing before it, and what was before it. -/
def bared : Doc → Doc × Option Trivia
  | .tok t => (.tok { t with trivia := {} }, some t.trivia)
  | .append a b =>
    match bared a with
    | (a, some t) => (.append a b, some t)
    | (a, none) => let (b, t) := bared b; (.append a b, t)
  | .flat d => let (d, t) := bared d; (.flat d, t)
  | .head d => let (d, t) := bared d; (.head d, t)
  | .group o h n d => let (d, t) := bared d; (.group o h n d, t)
  | d => (d, none)

/-- Whether a token would go on with the line before it (lexical.terminator-insertion). -/
def goesOn (d : Doc) : Bool :=
  d.tokens.head?.any fun t => t.text = ['.'] || t.text = ['|']

/-- A statement. -/
def stmt (ks : List Kid) : Form :=
  match ks with
  | .node _ f :: rest =>
    let d := f.doc ++ row rest
    let wrapped : Option Doc := if goesOn d then
        let (e, t) := bared f.doc
        some (.tok { text := ['('], kind := .opens, role := .opens, trivia := t.getD {} } ++ e
          ++ .tok { text := [')'], kind := .closes, role := .closes } ++ row rest)
      else none
    if rest.isEmpty then { f with shape := { f.shape with wrapped := wrapped } }
    else ⟨d, { wrapped := wrapped }⟩
  | _ => row ks

/-! ## Control -/

/-- What comes before the block of a row, and the rest from it on. -/
def atBlock (ks : List Kid) : List Kid × List Kid := ks.span (!·.isNode .block)

/-- A head and its body. -/
def headed (ks : List Kid) : Doc :=
  let (front, rest) := atBlock ks
  .head (row front) ++ row rest

/-- An `if`. With an `else` it is one group, whose branches are all on one line or each on lines of
its own. -/
def ifForm (ks : List Kid) : Form :=
  let (front, rest) := atBlock ks
  let branches := .head (row front) ++ .all (rest.map fun
    | .node _ f => f.shape.branch.getD f.doc
    | k => row [k])
  { doc := if rest.length ≤ 1 then headed ks else .group false none 0 branches
    shape := { branch := some branches } }

/-- A `match`, or the arms of another form, one per line. -/
def withArms (body : Bool) (head : List Kid → Doc) (ks : List Kid) : Doc :=
  let (front, rest) := ks.span fun k => !(k.isPunct .lbrace || k.is .armsBrace)
  match ends? rest with
  | some (o, inner, c) =>
    head front ++ braces false true (if body then o.asBody else o.as .brace)
      ((forms inner).map (·.doc)) c
  | none => row ks

def matchForm (ks : List Kid) : Doc := withArms true (fun ks => .head (row ks)) ks

/-- A handler, short when it gives one operation, as a block of one statement is. -/
def handlerForm (ks : List Kid) : Doc :=
  let (front, rest) := ks.span (!·.isPunct .lbrace)
  match ends? rest with
  | some (o, inner, c) => row front ++ braces true true o.asBody ((forms inner).map (·.doc)) c
  | none => row ks

/-- The arm of a `catch`, which without braces may end with a block that opens on its line. -/
def catchArm (ks : List Kid) : Form :=
  match ks.reverse with
  | .node _ f :: front =>
    { doc := row ks, shape := { fallback := f.shape.fallback.map (row front.reverse ++ ·) } }
  | _ => row ks

/-! ## Operators -/

/-- Each operator and the operand after it, and the rest of the row. The two halves of `>>` are one
token. -/
def operands : List Kid → List (Word × Form) × List Kid
  | .leaf _ w :: .node _ f :: ks => ((w, f) :: (operands ks).1, (operands ks).2)
  | .leaf t w :: .leaf u v :: .node n f :: ks =>
    if w.text = ['>'] ∧ v.text = ['>'] ∧ !v.trivia.comments then
      (({ w with text := ['>', '>'] }, f) :: (operands ks).1, (operands ks).2)
    else ([], .leaf t w :: .leaf u v :: .node n f :: ks)
  | ks => ([], ks)

/-- A chain of operands. Those of one operator are a group, which breaks after each operator. A `>`
or a `>>` could close a type and end the line, so none breaks after it
(lexical.continuing-expression). -/
def chain : (left : Doc) → (last : Option Text) → List (Word × Form) → Doc
  | left, _, [] => .group false none 0 left
  | left, last, (w, f) :: rest =>
    let left := if last.all (· = w.text) then left else .group false none 0 left
    let gap : Doc := if w.text.head? = some '>' ∧ w.text ≠ ['>', '='] then .nil else .gap .soft
    chain (left ++ w.as .spaced ++ gap ++ f.doc) (some w.text) rest

def level (ks : List Kid) : Form :=
  match ks with
  | [.node _ f] => f
  | .node _ f :: rest =>
    let (os, rest) := operands rest
    if rest.isEmpty then chain f.doc none os else row ks
  | _ => row ks

/-- `a else b`, which breaks before the `else`, unless `b` is a block: it opens on the line where
`a` ends. -/
def fallback (ks : List Kid) : Form :=
  match ks with
  | [.node _ f] => f
  | [.node _ a, .leaf _ w, .node _ b] =>
    let before := a.doc.size + 1
    match b.shape.fallback with
    | some d =>
      let hug := some before
      ⟨.group false hug 0 (a.doc ++ w.as .spaced ++ d), { orElse := some hug }⟩
    | none =>
      let hug := b.shape.orElse.bind id |>.map (before + ·)
      ⟨.group false hug 0 (a.doc ++ .gap .soft ++ w.as .spaced ++ b.doc), { orElse := some hug }⟩
  | _ => row ks

/-- A `try`. The one arm of its `catch` goes on a line of its own when the whole doesn't fit, unless
its body is a block. -/
def tryForm (t : Word) (e : Form) (rest : List Kid) : Doc :=
  let d := t.as .spaced ++ e.doc
  .group false none 0 (match rest with
    | [.leaf _ c, .node _ arm] =>
      match arm.shape.fallback with
      | some a => d ++ c.as .spaced ++ a
      | none => d ++ .gap .soft ++ c.as .spaced ++ arm.doc
    | .leaf _ c :: arms => d ++ c.as .spaced ++ withArms false row arms
    | _ => d ++ row rest)

/-- A closure. -/
def closure (ks : List Kid) : Form :=
  match ks.reverse with
  | .node _ body :: front =>
    let keys := front.reverse
    let d : Doc := match keys with
      | .leaf _ o :: rest =>
        match rest.reverse with
        | .leaf _ c :: inner => o.as .barOpen ++ row inner.reverse ++ c.as .barClose
        | _ => o.as .spaced ++ row rest
      | _ => row keys
    ⟨d ++ body.doc, { closure := body.shape.fallback.map fun _ => d.size }⟩
  | _ => row ks

def unary (ks : List Kid) : Form :=
  match ks with
  | [.leaf (.punct .minus) w, .node _ f] => ⟨minus w ++ f.doc, { literal := f.shape.number }⟩
  | [.leaf (.punct .bang) w, .node _ f] => (w.as .prefix ++ f.doc : Doc)
  | .leaf (.keyword .try) t :: .node _ e :: rest => tryForm t e rest
  | .leaf (.punct .pipe) _ :: _ | .leaf (.punct .pipePipe) _ :: _ => closure ks
  | .leaf (.keyword .resume) w :: .leaf _ o :: rest =>
    (w.as .word ++ o.as .tight ++ .element ++ row rest : Doc)
  | [.node _ f] => f
  | _ => row ks

/-! ## Macros of code -/

/-- A splice, `$x` or `$(e)`, or a spread of one, `$..x`. -/
def splice (ks : List Kid) : Doc := rowAs kindOf true ks

end Stilt.Format
