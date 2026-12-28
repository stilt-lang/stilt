import Stilt.Format.Stream

/-!
# Laying out a row of tokens

`render` writes a row of tokens: it decides which groups go on one line, breaks the lines, writes
the comments and the blank lines, and indents.

A group goes on one line when nothing in it forces a break and the whole line fits in 100 columns:
the line up to the group, the group, and the rest of the line after it, up to where it may break. A
comment that ends a line doesn't count. A group that doesn't fit breaks at each of its gaps, and
the groups in it then decide for themselves. One that ends in a block, or in the arguments of its
last call, may keep its start on the line, when that fits, and break only after it.

Each bracket indents the lines in it by one level more than the line that it opens on, and its
closing bracket goes back to that line's level.
-/

namespace Stilt.Format

open Stilt.Lexical

/-- The columns that a line may take. -/
def lineWidth : Nat := 100

/-- The indentation of a level. -/
def indent (level : Nat) : Text := List.replicate (2 * level) ' '

/-! ## Text on several lines

The groups of a macro's use are written as they are, on several lines if need be
(macros.formatting). -/

/-- The lines of a text. -/
def splitLines : Text → List Text
  | [] => [[]]
  | '\n' :: w => [] :: splitLines w
  | c :: w =>
    match splitLines w with
    | l :: ls => (c :: l) :: ls
    | [] => [[c]]

/-- How many spaces begin a line. -/
def spacesOf (l : Text) : Nat := (l.takeWhile (· == ' ')).length

/-- The lines of a token's text, written on a line that begins `inner` columns past the
indentation of the code. When that is a line in an earlier group, the lines have no indentation of
their own. -/
def placed (inner : Nat) (w : Text) : List Text :=
  match splitLines w with
  | l :: ls => l :: if inner = 0 then ls else ls.map (·.dropWhile (· == ' '))
  | [] => []

/-- How far past the indentation of the code a line begins, after lines of a token's text. -/
def innerAfter (inner : Nat) (ls : List Text) : Nat :=
  if ls.length ≤ 1 then inner else (ls.getLast?.map spacesOf).getD inner

/-! ## Where the text is -/

/-- How a group is laid out. -/
inductive Layout where
  | oneLine
  /-- At each of its gaps. -/
  | broken
  /-- On the line of its start up to the token that ends it, and after that as the groups in it
  decide. -/
  | hugging
  deriving DecidableEq, Repr

/-- An open group: its layout, and how many of its tokens come before the next one. -/
structure Opened where
  layout : Layout
  before : Nat
  group : Group
  deriving DecidableEq, Repr

/-- Where the text is. -/
structure Pos where
  /-- The columns of the line so far. -/
  col : Nat := 0
  /-- The indentation of the line. -/
  level : Nat := 0
  /-- How far past that indentation it begins, inside a macro's group. -/
  inner : Nat := 0
  /-- The level of the lines in each open bracket, the innermost first, and in the file. -/
  brackets : List Nat := [0]
  /-- The open groups, the innermost first. -/
  opened : List Opened := []
  /-- Whether the line goes on with an element. -/
  continued : Bool := false
  /-- How many brackets were open where the line begins. -/
  depth : Nat := 0
  deriving DecidableEq, Repr

namespace Pos

/-- The level of the lines in the innermost bracket. -/
def inside (s : Pos) : Nat := s.brackets.headD 0

/-- The level of a line that a token begins. -/
def levelOf (s : Pos) (i : Item) : Nat :=
  match i.token.role, i.start with
  | .closes, _ => s.inside - 1
  | _, .element => s.inside
  | _, .more => s.inside + 1
  | _, .head => s.inside + 2

/-- The next token is one further in each group. -/
def advance (s : Pos) : Pos :=
  { s with opened := s.opened.map fun o => { o with before := o.before + 1 } }

/-- Without the groups that have ended. -/
def close (s : Pos) : Pos :=
  { s with opened := s.opened.dropWhile fun o => o.group.size ≤ o.before }

/-- After the text of a token, a bracket is open or closed. -/
def bracket (s : Pos) (r : Role) : Pos :=
  match r with
  | .opens => { s with brackets := (s.level + 1) :: s.brackets }
  | .body =>
    let base := if s.continued && s.brackets.length ≤ s.depth then s.inside else s.level
    { s with brackets := (base + 1) :: s.brackets }
  | .closes => { s with brackets := s.brackets.tail }
  | .plain => s

end Pos

/-! ## What breaks -/

/-- Whether a gap that the innermost group decides stays on the line. -/
def stays : List Opened → Bool
  | [] => false
  | o :: _ =>
    match o.layout with
    | .oneLine => true
    | .broken => false
    | .hugging => o.group.hug.any (o.before ≤ ·) || o.before + 1 = o.group.size

/-- The columns that a token takes on a line, with the space before it. -/
def Item.width (i : Item) : Nat := i.space.toNat + i.token.text.length

/-- Whether a break is possible before a token, for what comes before it on the line. -/
def Item.mayBreak (i : Item) : Bool := i.token.trivia.comments || i.brk ≠ .never

/-- Whether the line breaks before a token whatever the groups around it. -/
def Item.forced (i : Item) : Bool := i.token.trivia.comments || i.brk = .always

/-- Whether an element of a list of literals fits on the rest of a line, with its comma. -/
def fills (col : Nat) (i : Item) (is : List Item) : Bool :=
  col + i.width + ((is.takeWhile (!·.mayBreak)).map (·.width)).sum ≤ lineWidth

/-- Whether the line breaks before a token, given those after it. -/
def breaks (s : Pos) (i : Item) (is : List Item) : Bool :=
  i.token.trivia.comments || match i.brk with
    | .always => true
    | .soft => !stays s.opened
    | .fill => !stays s.opened && !fills s.col i is
    | .never => false

/-- The columns of a run of tokens on one line. -/
def runWidth (is : List Item) : Nat := (is.map fun i => if i.token.mayGo then 0 else i.width).sum

/-- Whether nothing in a run of tokens forces a break. The gap before the first counts when it is
`owned`. -/
def runFree (owned : Bool) (is : List Item) : Bool :=
  (if owned then is else is.tail).all (!·.forced) && is.all (!·.token.text.contains '\n')

/-- Whether the rest of a line fits after a group that ends at the column `col`: the `tied` tokens
after it, and then up to where the line may break. -/
def fits : (tied : Nat) → (col inner : Nat) → List Item → Bool
  | _, col, _, [] => col ≤ lineWidth
  | tied, col, inner, i :: is =>
    if lineWidth < col then false
    else if (if tied = 0 then i.mayBreak else i.forced) then true
    else if i.token.mayGo && !(tied = 0 && is.head?.any (·.mayBreak)) then
      fits (tied - 1) col inner is
    else
      let ls := placed inner i.token.text
      let long := (ls.map (·.length)).sum + (ls.length - 1)
      fits (tied - 1) (col + i.space.toNat + long) (innerAfter inner ls) is

/-- How a group is laid out that begins with the first of some tokens. `outside` says whether the
line breaks before it. -/
def layoutOf (s : Pos) (outside : Bool) (g : Group) (is : List Item) : Layout :=
  let lead := if g.owned then 0 else ((is.head?.map (·.space.toNat)).getD 0)
  let start := if g.owned then s.col
    else if outside then 2 * (is.head?.map s.levelOf).getD 0 else s.col + lead
  let inner := if !g.owned && outside then 0 else s.inner
  let run := is.take g.size
  if runFree g.owned run && ((s.opened.head?.any (·.layout = .oneLine))
      || fits g.tied (start + (runWidth run - lead)) inner (is.drop g.size)) then .oneLine
  else
    match g.hug with
    | none => .broken
    | some h =>
      let run := is.take (h + 1)
      if runFree g.owned run && start + (runWidth run - lead) ≤ lineWidth then .hugging else .broken

/-- Opens the groups that begin with the first of some tokens. -/
def openGroups (outside : Bool) (is : List Item) : List Group → Pos → Pos
  | [], s => s
  | g :: gs, s =>
    openGroups outside is gs { s with opened := ⟨layoutOf s outside g is, 0, g⟩ :: s.opened }

/-! ## Writing -/

/-- The blank lines and the comments of a gap, each comment at a level. There is no blank line just
after an opening bracket or just before a closing one. -/
def gapLines (level : Nat) (opens closes : Bool) (ls : List Line) : Text :=
  let ls := if opens && ls.head? = some .blank then ls.tail else ls
  let ls := if closes && ls.getLast? = some .blank then ls.dropLast else ls
  ls.flatMap fun
    | .blank => ['\n']
    | .comment w => indent level ++ w ++ ['\n']

/-- The comment that ends a line. -/
def ending (t : Trivia) : Text := (t.trailing.map (' ' :: ·)).getD []

/-- What a gap holds when the line breaks in it. `after` is the role of the token before it. -/
def lineBreak (s : Pos) (after : Role) (i : Item) : Text :=
  let closes := i.token.role = .closes
  ending i.token.trivia ++ '\n' ::
    gapLines (if closes then s.inside else s.levelOf i) (after = .opens || after = .body) closes
      i.token.trivia.lines ++ indent (s.levelOf i)

/-- Where the text is after a line break. -/
def Pos.broken (s : Pos) (i : Item) : Pos :=
  { s with
    col := 2 * s.levelOf i
    level := s.levelOf i
    inner := 0
    continued := i.start ≠ .element && i.token.role ≠ .closes
    depth := s.brackets.length }

/-- A token's text, its lines after the first at the level of the line. -/
def written (level : Nat) : List Text → Text
  | [] => []
  | l :: ls => l ++ ls.flatMap fun l => '\n' :: if l = [] then [] else indent level ++ l

/-- Where the text is after a token's. -/
def Pos.past (s : Pos) (ls : List Text) : Pos :=
  { s with
    col := match ls with
      | [] => s.col
      | [l] => s.col + l.length
      | _ :: ls => match ls.getLast?.getD [] with
        | [] => 0
        | l => 2 * s.level + l.length
    inner := innerAfter s.inner ls }

/-- The end of a file: the comment that ends its last line, one newline, and the comments after it.
A file without a token has only its comments. -/
def fileEnd (after : Option Role) (t : Trivia) : Text :=
  match after with
  | none => gapLines 0 true true t.all
  | some _ => ending t ++ '\n' :: gapLines 0 false true t.lines

/-- What stands before a token, and where the text is after it. `here` says whether the line breaks
there. -/
def gapOf (after : Option Role) (here : Bool) (s : Pos) (i : Item) : Text × Pos :=
  match after with
  | none => (gapLines 0 true false i.token.trivia.all, s)
  | some r =>
    if here then (lineBreak s r i, s.broken i)
    else if i.space then ([' '], { s with col := s.col + 1 })
    else ([], s)

/-- Writes a file's row of tokens. `last` stands after the last of them, and `after` is the role of
the token before the row, if there is one. -/
def render (last : Trivia) : (after : Option Role) → Pos → List Item → Text
  | after, _, [] => fileEnd after last
  | after, s, i :: is =>
    let outside := breaks s i is
    let s := openGroups outside (i :: is) i.groups s
    let here := if i.groups.any (·.owned) then breaks s i is else outside
    let next := is.head?.any fun j => breaks s.advance j is.tail
    if i.token.mayGo && !next then render last (some i.token.role) s.advance is
    else
      let g := gapOf after here s i
      let s := g.2
      let ls := placed s.inner i.token.text
      g.1 ++ written s.level ls
        ++ render last (some i.token.role) ((s.past ls).bracket i.token.role).advance.close is

end Stilt.Format
