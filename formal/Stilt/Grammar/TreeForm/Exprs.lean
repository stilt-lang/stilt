import Stilt.Grammar.TreeForm.Types

/-!
# The tree form of macros and expressions
-/

namespace Stilt.Grammar

open Stilt.Lexical Items

namespace TreeForm

/-! ## Macros -/

/-- A repetition: `(rep SEP OP M…)`, with `_` for no separator. -/
def repetition (is : List Item) : Sx :=
  let (inner, rest) := group (isPunct .rparen) is.tail
  let words := rest.flatMap fun
    | .leaf _ a => [Sx.atom (spell a.tok)]
    | .node _ _ => []
  let words := if words.length = 1 then .atom ['_'] :: words else words
  .tagged "rep" (words ++ tokenTrees inner)

/-- A piece of a macro's pattern or template. -/
def piece (is : List Item) : List Sx :=
  match is with
  | .leaf (.punct .dollar) _ :: .leaf (.punct .lparen) _ :: _ => [repetition is]
  | .leaf (.punct .dollar) _ :: .leaf _ x :: rest =>
    [.tagged "frag" (.atom (spell x.tok) :: rest.tail.flatMap fun
      | .leaf _ a => [Sx.atom (spell a.tok)]
      | .node _ _ => [])]
  | .leaf .token a :: _ => tokenTree a
  | _ => [brackets is]

def macroArm (is : List Item) : Sx :=
  let front := is.takeWhile (!isPunct .fatArrow ·)
  let block := front.dropWhile (!isPunct .dollar ·)
  let group := front.takeWhile (!isPunct .dollar ·)
  .tagged "arm" (brackets group :: (if block.isEmpty then [] else piece block)
    ++ [.tagged "template" (of .templateItem is)])

/-! ## Expressions -/

/-- `(OP A B)`, for each operator in turn. The two halves of `>>` are one. -/
def binary : (left : Sx) → List Item → Sx
  | left, .node _ out :: rest => binary (.list (left :: out)) rest
  | left, .leaf .firstHalf _ :: .leaf .secondHalf a :: .node _ out :: rest
  | left, .leaf _ a :: .node _ out :: rest => binary (.list (.atom (spell a.tok) :: left :: out)) rest
  | left, _ => left

def level (is : List Item) : Sx :=
  match is with
  | .node _ [a] :: rest => binary a rest
  | _ => .list []

/-- `(.. E)`, `(inout E)`, or `E`, for an element of a list or an argument. -/
def element (is : List Item) : List Sx := (spreadOr is).map (withMode is)

/-- The parts of a literal's braces: `(.. E)` for an update, and its fields. -/
def fields (is : List Item) : List Sx :=
  (parts (group (isPunct .rbrace) is).1).flatMap field
where
  field (is : List Item) : List Sx :=
    match is with
    | .leaf (.punct .dotDot) _ :: rest => [.tagged ".." (nodes rest)]
    | .leaf _ _ :: _ => [.list (name is :: nodes is)]
    | [.node _ out] => out
    | _ => [.list (nodes is)]

/-- The parts of an interpolated string, its empty text parts left out. -/
def interpolated : List Item → List Sx
  | .node _ out :: .leaf .format a :: rest => .tagged "splice" (out ++ [.str (spell a.tok)]) :: interpolated rest
  | .node _ out :: rest => .tagged "splice" out :: interpolated rest
  | .leaf _ a :: rest =>
    (match spell a.tok with | [] => [] | w => [Sx.str w]) ++ interpolated rest
  | [] => []

def quote (is : List Item) : Sx :=
  match is.tail with
  | .leaf (.keyword .type) _ :: rest => .tagged "quote-type" (nodes rest)
  | .leaf (.word .pattern) _ :: rest => .tagged "quote-pattern" (nodes rest)
  | .leaf (.word .field) _ :: rest => .tagged "quote-field" (nodes rest)
  | rest => .tagged "quote" (nodes rest)

/-- The forms that a keyword begins, whole. -/
def keywordForm (k : Keyword) (is : List Item) : Option Sx :=
  let inner := afterLeaf (.punct .lbrace) is
  match k with
  | .match => some (.tagged "match" (nodes is))
  | .loop => some (.tagged "loop" (nodes is))
  | .while => some (.tagged "while" (nodes is))
  | .for => some (.tagged "for" (nodes is))
  | .comptime => some (.tagged "comptime" [match is.tail with
    | .leaf (.keyword .match) _ :: _ => .tagged "match" (nodes is)
    | .leaf (.keyword .for) _ :: _ => .tagged "for" (nodes is)
    | rest => (nodes rest).head?.getD (.list [])])
  | .handler => some (.tagged "handler" (of .effectRef is ++ answer is ++ nodes inner))
  | .with => some (.tagged "with" [.list (nodes (is.filter (!isBlock ·))), (first? .block is).getD (.list [])])
  | .when => some (.tagged "when" [.list (is.flatMap fun
      | .leaf .lower a => [.atom (spell a.tok)]
      | _ => []), (first? .block is).getD (.list [])])
  | .unsafe => some (.tagged "unsafe" (is.flatMap fun
      | .leaf .str a => [.str (spell a.tok)]
      | .node _ out => out
      | _ => []))
  | _ => none
where
  isBlock : Item → Bool
    | .node .block _ => true
    | _ => false

/-- The fields, calls and indexes on a form. -/
def suffixes : (fuel : Nat) → (e : Sx) → List Item → Sx
  | 0, e, _ => e
  | fuel + 1, e, is =>
    match is with
    | .leaf (.punct .dot) _ :: .leaf _ a :: rest =>
      suffixes fuel (.tagged "field" [e, .atom (spell a.tok)]) rest
    | .leaf (.punct .dot) _ :: .node _ out :: rest => suffixes fuel (.tagged "field" (e :: out)) rest
    | .leaf (.punct .lparen) _ :: _ =>
      let (inner, rest) := group (isPunct .rparen) is
      suffixes fuel (.tagged "call" (e :: (parts inner).flatMap element)) rest
    | .leaf (.punct .lbracket) _ :: _ =>
      let (inner, rest) := group (isPunct .rbracket) is
      suffixes fuel (.tagged "index" (e :: nodes inner)) rest
    | _ => e

/-- The items of a form that braces end, and those after it. -/
def braced (is : List Item) : List Item × List Item :=
  let front := is.takeWhile (!isPunct .rbrace ·)
  (front ++ (is.drop front.length).take 1, is.drop (front.length + 1))

/-- The first form of some items, and the items after it. -/
def primary (is : List Item) : Sx × List Item :=
  match is with
  | .leaf (.punct .lparen) _ :: _ =>
    let (inner, rest) := group (isPunct .rparen) is
    (tuple inner element, rest)
  | .leaf (.punct .lbracket) _ :: _ =>
    let (inner, rest) := group (isPunct .rbracket) is
    (.tagged "list" ((parts inner).flatMap element), rest)
  | .leaf .recordBrace _ :: _ =>
    (.tagged "record-lit" (fields is), (group (isPunct .rbrace) is).2)
  | .leaf .str a :: rest => (.str (spell a.tok), rest)
  | .leaf .strHead _ :: _ =>
    let front := is.takeWhile (!isLeaf .strTail ·)
    let after := is.drop front.length
    (.tagged "interp" (interpolated (front ++ after.take 1)), after.tail)
  | .leaf (.punct .dot) _ :: _ => (.atom ['.'], is)
  | .leaf (.keyword .Self) a :: rest => named [spell a.tok] rest (.atom (spell a.tok), rest)
  | .leaf (.keyword k) a :: rest =>
    let block := is.takeWhile fun | .node .block _ => false | _ => true
    let whole := match k with
      | .match | .handler => braced is
      | .comptime => if has .lbrace is ∧ (is.drop block.length).isEmpty then braced is
        else match is.tail with
          | .node _ _ :: rest => (is.take 2, rest)
          | _ => (is.take (block.length + 1), is.drop (block.length + 1))
      | _ => (is.take (block.length + 1), is.drop (block.length + 1))
    match keywordForm k whole.1 with
    | some e => (e, whole.2)
    | none => (.atom (spell a.tok), rest)
  | .node _ out :: rest => (out.head?.getD (.list []), rest)
  | .leaf _ a :: rest =>
    let (ws, after) := path is
    named ws after (.atom (spell a.tok), rest)
  | [] => (.list [], [])
where
  /-- A struct literal or a use of a macro, or else `other`. -/
  named (ws : List Text) (after : List Item) (other : Sx × List Item) : Sx × List Item :=
    match after with
    | .leaf (.punct .lbrace) _ :: _ =>
      (.tagged "struct" (joined ws :: fields after), (group (isPunct .rbrace) after).2)
    | .leaf (.punct .bang) _ :: .node _ g :: .node .brace b :: rest =>
      (.tagged "macro" (joined ws :: g ++ b), rest)
    | .leaf (.punct .bang) _ :: .node _ g :: rest => (.tagged "macro" (joined ws :: g), rest)
    | _ => other

def postfixForm (is : List Item) : Sx :=
  let (e, rest) := primary is
  suffixes (rest.length + 1) e rest

/-- A closure's parameter. -/
def closureParam (is : List Item) : List Sx :=
  if hasWord .inout is then [.tagged "inout" (name is :: of .type is)]
  else [annotated (of .alt is) is]

def unary (is : List Item) : Sx :=
  match is with
  | .leaf (.punct .minus) _ :: rest => .tagged "neg" (nodes rest)
  | .leaf (.punct .bang) _ :: rest => .tagged "not" (nodes rest)
  | .leaf (.keyword .try) _ :: .node _ e :: rest =>
    .tagged "try" (e ++ if rest.isEmpty then [] else [.tagged "catch" (nodes rest)])
  | .leaf (.keyword .raise) _ :: rest => .tagged "raise" (nodes rest)
  | .leaf (.keyword .return) _ :: rest => .tagged "return" (nodes rest)
  | .leaf (.keyword .resume) _ :: rest => .tagged "resume" (nodes rest)
  | .leaf (.keyword k) _ :: _ => .atom k.text
  | .leaf (.punct .pipePipe) _ :: rest => .tagged "closure" (.list [] :: nodes rest)
  | .leaf (.punct .pipe) _ :: _ =>
    let (inner, rest) := group (isPunct .pipe) is
    .tagged "closure" (.list ((parts inner).flatMap closureParam) :: nodes rest)
  | _ => ((nodes is).head?).getD (.list [])

/-- `let` and `var`. -/
def binding (tag : String) (is : List Item) : Sx :=
  .tagged tag (annotated (of .pattern is) is
    :: nodes (afterLeaf (.punct .eq) is))

def stmt (is : List Item) : Sx :=
  match is with
  | .leaf (.keyword .let) _ :: rest => binding "let" rest
  | .leaf (.keyword .var) _ :: rest => binding "var" rest
  | .leaf (.keyword k) _ :: rest => .list (.atom k.text :: nodes rest)
  | .node _ out :: .leaf _ op :: rest => .list (.atom (spell op.tok) :: out ++ nodes rest)
  | _ => (nodes is).head?.getD (.list [])

/-- `(if E BLOCK ELSE?)`, where `E` may be `(let P E)` or `(bound T BOUND…)`. -/
def ifForm (is : List Item) : Sx :=
  let cond := is.tail.takeWhile fun | .node .block _ => false | _ => true
  let rest := is.drop (cond.length + 1)
  let cond := if hasWord .let cond then [.tagged "let" (nodes cond)]
    else if has .colon cond then [.tagged "bound" (name cond :: nodes cond)] else nodes cond
  .tagged "if" (cond ++ nodes rest)

/-- An arm of a `match` or of a `catch`. -/
def arm (is : List Item) : Sx :=
  let front := is.takeWhile (!isPunct .fatArrow ·)
  let guard := front.drop 1
  let extra : List Sx := if guard.isEmpty then []
    else if hasWord .if guard then [.tagged "if" (nodes guard)]
    else [.tagged "because" (guard.flatMap fun
      | .leaf .str a => [.str (spell a.tok)]
      | _ => [])]
  .tagged "arm" (nodes (is.take 1) ++ extra ++ nodes (is.drop front.length))

def iterable (is : List Item) : Sx :=
  match is with
  | .node _ a :: .leaf _ op :: rest => .list (.atom (spell op.tok) :: a ++ nodes rest)
  | _ => (nodes is).head?.getD (.list [])

/-- `(FIELD E)`, or a splice's field, or a spread of fields. -/
def fieldInit (is : List Item) : Sx :=
  match is with
  | [.node .spread out] => out.head?.getD (.list [])
  | .leaf _ _ :: rest => .list [name is, (nodes rest).head?.getD (name is)]
  | _ => .list (nodes is)

/-- `($ x)`, `($ E)`, `($.. x)` or `($.. E)`. -/
def splice (tag : String) (is : List Item) : Sx :=
  match nodes is with
  | [] => .tagged tag [name is]
  | out => .tagged tag out

end TreeForm

open TreeForm in
/-- What a production prints as, from its items. `line` prints a line of a doc comment. -/
def treeOf (line : Text → Sx) (n : Name) (is : List Item) : List Sx :=
  match n with
  | .file => [file is]
  | .item => [item line is]
  | .limits => [.tagged "without" (is.tail.flatMap fun
      | .leaf (.punct .comma) _ => []
      | .leaf _ a => [.atom (spell a.tok)]
      | _ => [])]
  | .inherentMember | .implMember | .traitMember =>
    if n = .traitMember then
      [documented line is (if hasWord .fn is then function "fn" is else .tagged "const" (name is :: nodes is))]
    else [documented line is (marked is ((nodes is).head?.getD (.list [])))]
  | .fn => [function "fn" is]
  | .macro => [function "macro-decl" is]
  | .generics => [.list ((TreeForm.generics is).1.getD [])]
  | .generic => TreeForm.generic is
  | .bound => [TreeForm.bound is]
  | .whereClause | .implWhere => [.tagged "where" (nodes is)]
  | .whereBound | .nextBound => [.list (joined (path is).1 :: nodes is)]
  | .typeDecl => [typeDecl is]
  | .field => [.list (name is :: nodes is)]
  | .variant => [variant is]
  | .payload => [payload is]
  | .trait => [.tagged "trait" (name is :: paramsOf is ++ of .traitMember is)]
  | .const => [.tagged "const" (name is :: nodes is)]
  | .test => [.tagged "test" (is.flatMap fun
      | .leaf .str a => [.str (spell a.tok)]
      | .node _ out => out
      | _ => [])]
  | .effect => [.tagged "effect" (name is :: paramsOf is ++ of .operation is)]
  | .operation =>
    let (ps, rest) := params is
    [documented line is (.tagged "op" [name is, ps, result rest, row rest])]
  | .syntax => [.tagged "syntax" (name is :: nodes is)]
  | .macroArm => [macroArm is]
  | .matcher | .templateItem => piece is
  | .paren | .bracket | .brace => [brackets is]
  | .type => [TreeForm.type is]
  | .fnType => [fnType is]
  | .effectRef => [effectRef is]
  | .row => [rowTree is]
  | .pattern => [TreeForm.pattern is]
  | .alt => [TreeForm.alt is]
  | .fieldPattern => [fieldPattern is]
  | .block => [.tagged "block" (nodes is)]
  | .stmt => [stmt is]
  | .splice => [splice "$" is]
  | .spread => [splice "$.." is]
  | .fieldInit => [fieldInit is]
  | .if => [ifForm is]
  | .matchArm | .catchArm _ => [arm is]
  | .iterable => [iterable is]
  | .quote => [quote is]
  | .expr .fallback _ => [match nodes is with
    | [a, b] => .tagged "else" [a, b]
    | out => out.head?.getD (.list [])]
  | .expr _ _ => [level is]
  | .unary _ => [unary is]
  | .postfix _ => [postfixForm is]

/-- The items of a row of trees. -/
def itemsOf (line : Text → Sx) : Forest Term Name Seen → List Item
  | .nil => []
  | .leaf t a rest => .leaf t a :: itemsOf line rest
  | .node n kids rest => .node n (treeOf line n (itemsOf line kids)) :: itemsOf line rest

end Stilt.Grammar
