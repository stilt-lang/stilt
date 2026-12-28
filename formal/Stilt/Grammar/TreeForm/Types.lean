import Stilt.Grammar.TreeForm.Items

/-!
# The tree form of declarations, types and patterns
-/

namespace Stilt.Grammar

open Stilt.Lexical Items

namespace TreeForm

/-- `<T, …>` after a path: the path alone, or `(PATH T…)`. -/
def applied (path : Sx) (args : List Item) (part : List Item → List Sx) : Sx :=
  match args with
  | .leaf (.punct .lt) _ :: _ =>
    .list (path :: (parts (group (isLeaf .close) args).1).flatMap part)
  | _ => path

/-- A type argument: a type, or a literal as it is written. -/
def typeArg (is : List Item) : List Sx :=
  match nodes is with
  | [] => [.atom (is.flatMap fun | .leaf _ a => spell a.tok | .node _ _ => [])]
  | out => out

/-- `(record-type (FIELD T)…)`, ending with `..` for an open one. -/
def recordType (is : List Item) : Sx :=
  .tagged "record-type" (nodes is ++ if has .dotDot is then [.atom ['.', '.']] else [])

/-- `(-> T)`, when an answer type is written. -/
def answer (is : List Item) : List Sx :=
  if has .arrow is then [.tagged "->" (of .type is)] else []

def row (is : List Item) : Sx := (first? .row is).getD (.tagged "row" [])

def type (is : List Item) : Sx :=
  match is with
  | .leaf (.punct .lparen) _ :: _ => tuple (group (isPunct .rparen) is).1 spreadOr
  | .leaf (.punct .lbrace) _ :: _ => recordType is
  | .leaf (.keyword .handler) _ :: _ => .tagged "handler" (of .effectRef is ++ answer is ++ [row is])
  | .node _ out :: _ => out.head?.getD (.list [])
  | _ =>
    let (ws, rest) := path is
    match rest with
    | .leaf (.punct .bang) _ :: rest => .tagged "macro" (joined ws :: nodes rest)
    | _ => applied (joined ws) rest typeArg

def bound (is : List Item) : Sx :=
  match is with
  | .leaf (.punct .lbrace) _ :: _ => recordType is
  | _ => let (ws, rest) := path is; applied (joined ws) rest nodes

/-- A generic: `T`, `(T BOUND…)`, `(.. T BOUND…)`, `e` or `(value n T)`. -/
def generic (is : List Item) : List Sx :=
  match is with
  | [.node .generic out] => out
  | _ => match first? .type is, of .bound is with
  | some t, _ => [.tagged "value" [name is, t]]
  | none, bounds =>
    if has .dotDot is then [.tagged ".." (name is :: bounds)]
    else if bounds.isEmpty then [name is] else [.list (name is :: bounds)]

/-- The list `<…>` that begins some items, if there is one, and the items after it. -/
def generics (is : List Item) : Option (List Sx) × List Item :=
  match is with
  | .leaf (.punct .lt) _ :: _ =>
    let (inner, rest) := group (isLeaf .close) is
    (some ((parts inner).flatMap generic), rest)
  | _ => (none, is)

def withMode (is : List Item) (tree : Sx) : Sx :=
  if hasWord .inout is then .tagged "inout" [tree] else tree

def param (is : List Item) : List Sx :=
  let ty := of .type is ++ of .fnType is
  let mode := if hasWord .inout is then "inout" else ""
  if is.any (isLeaf (.word .escaping)) then [.tagged "escaping" (escaped is :: ty)]
  else if hasWord .self is then
    let self := Sx.atom Keyword.self.text
    match ty with
    | [] => [withMode is self]
    | _ => [if mode = "" then .list (self :: ty) else .tagged mode (self :: ty)]
  else [if mode = "" then .list (name is :: ty) else .tagged mode (name is :: ty)]
where
  escaped (is : List Item) : Sx := name (afterLeaf (.word .escaping) is)

/-- The list `(…)` of a function's parameters, and the items after it. -/
def params (is : List Item) : Sx × List Item :=
  let (inner, rest) := group (isPunct .rparen) (is.dropWhile (!isPunct .lparen ·))
  (.list ((parts inner).flatMap param), rest)

/-- A function's result: its type, `(tuple)` when it has none, or `(inout T)`. -/
def result (is : List Item) : Sx :=
  if has .arrow is then withMode is ((first? .type is).getD (.list [])) else .tagged "tuple" []

/-- `(TAG NAME (GENERIC…) (PARAM…) RETURN ROW WHERE? LIMITS? BODY?)`. -/
def function (tag : String) (is : List Item) : Sx :=
  let (ps, rest) := params is
  .tagged tag ([name is, (first? .generics is).getD (.list []), ps, result rest, row rest]
    ++ of .whereClause rest ++ of .limits rest ++ of .block rest
    ++ if has .question rest then [.atom ['?']] else [])

def fnType (is : List Item) : Sx :=
  let (gs, _) := generics is.tail
  let (inner, rest) := group (isPunct .rparen) (is.dropWhile (!isPunct .lparen ·))
  let limits := rest.dropWhile (!isLeaf .withoutBrace ·)
  .tagged "fn" ((gs.map fun gs => .list gs).toList
    ++ [.list ((parts inner).flatMap fun p => (spreadOr p).map (withMode p)), result rest, row rest]
    ++ if limits.isEmpty then []
      else [.tagged "without" (limits.flatMap fun
        | .leaf (.word w) _ => [.atom w.text]
        | _ => [])])

def effectRef (is : List Item) : Sx :=
  match is with
  | .leaf (.keyword .async) _ :: _ => .atom Keyword.async.text
  | _ => bound is

def rowElem (is : List Item) : List Sx :=
  match is with
  | .leaf (.word .io) _ :: _ => [.atom Contextual.io.text]
  | .leaf (.keyword .raise) _ :: rest => [.tagged "raise" (nodes rest)]
  | _ => [effectRef is]

def rowTree (is : List Item) : Sx :=
  .tagged "row" <| match is with
    | .leaf (.punct .lbrace) _ :: _ => (parts (group (isPunct .rbrace) is).1).flatMap rowElem
    | _ => rowElem is

/-! ## Patterns -/

/-- `P`, or `(or P…)`. -/
def pattern (is : List Item) : Sx :=
  match nodes is with
  | [p] => p
  | ps => .tagged "or" ps

/-- The end of a pattern with a rest: `..` or `(.. rest)`. -/
def rest (is : List Item) : List Sx :=
  match is.dropWhile (!isPunct .dotDot ·) with
  | [] => []
  | _ :: .leaf .lower a :: _ => [.tagged ".." [.atom (spell a.tok)]]
  | _ => [.atom ['.', '.']]

def alt (is : List Item) : Sx :=
  match is with
  | .leaf (.punct .lparen) _ :: _ => tuple (group (isPunct .rparen) is).1 nodes
  | .leaf (.punct .lbrace) _ :: _ => .tagged "record" (.atom ['_'] :: nodes is ++ rest is)
  | .leaf (.punct .lbracket) _ :: _ => .tagged "list" (nodes is ++ rest is)
  | .leaf .str a :: _ => .str (spell a.tok)
  | .node _ out :: _ => out.head?.getD (.list [])
  | _ =>
    match path is with
    | ([], _) => .atom (is.flatMap fun | .leaf _ a => spell a.tok | .node _ _ => [])
    | (ws, .leaf (.punct .bang) _ :: more) => .tagged "macro" (joined ws :: nodes more)
    | (ws, .leaf (.punct .lbrace) _ :: more) =>
      .tagged "record" (joined ws :: nodes more ++ rest more)
    | (ws, .leaf (.punct .lparen) _ :: more) => .list (joined ws :: nodes more)
    | (ws, _) => joined ws

/-- `(FIELD P)`, where a field alone is a binding of its name. -/
def fieldPattern (is : List Item) : Sx :=
  let field := (first? .splice is).getD (name is)
  .list [field, (first? .pattern is).getD field]

/-! ## Declarations -/

/-- `P`, or `(: P T)` with a type. -/
def annotated (p : List Sx) (is : List Item) : Sx :=
  match of .type is with
  | [] => p.head?.getD (.list [])
  | t => .tagged ":" (p ++ t)

/-- `(params P…)`, when a trait or an effect has parameters. -/
def paramsOf (is : List Item) : List Sx :=
  match generics (is.dropWhile (!isPunct .lt ·)) with
  | (some ps, _) => [.tagged "params" ps]
  | _ => []

def typeDecl (is : List Item) : Sx :=
  let body := afterLeaf (.punct .eq) is
  .tagged "type" [name is, .list ((generics (is.dropWhile (!isPunct .lt ·))).1.getD []),
    if has .question body then .atom ['?']
    else if has .lbrace body then .tagged "record" (nodes body)
    else .tagged "variants" (nodes body)]

/-- `Name`, or `(Name PAYLOAD…)`. -/
def variant (is : List Item) : Sx :=
  if has .lparen is then .list (name is :: nodes is) else name is

/-- `T`, or `(name T)`. -/
def payload (is : List Item) : Sx :=
  if has .colon is then .list (name is :: nodes is) else (nodes is).head?.getD (.list [])

/-- A `doc` around a declaration, when it has doc comments. `line` prints each. -/
def documented (line : Text → Sx) (is : List Item) (tree : Sx) : Sx :=
  match is with
  | .leaf .doc a :: _ => .tagged "doc" (a.docs.map line ++ [tree])
  | _ => tree

/-- `(impl (GENERIC…) T MEMBER…)` or `(impl-trait (GENERIC…) TRAIT T MEMBER…)`. -/
def impl (is : List Item) : Sx :=
  let (gs, more) := generics is.tail
  let members := of .inherentMember is ++ of .implMember is
  let head := more.takeWhile fun i => !isLeaf (.keyword .for) i && !isWhere i && !isMember i
  let gs := Sx.list (gs.getD [])
  if hasWord .for more then
    .tagged "impl-trait" ([gs, bound head] ++ of .type (afterLeaf (.keyword .for) more)
      ++ of .implWhere is ++ members)
  else .tagged "impl" ([gs, type head] ++ of .implWhere is ++ members)
where
  isMember : Item → Bool
    | .node .inherentMember _ | .node .implMember _ => true
    | _ => false
  isWhere : Item → Bool
    | .node .implWhere _ => true
    | _ => false

/-- `pub`, then `extern` with a foreign function's C symbol, around a declaration. -/
def marked (is : List Item) (tree : Sx) : Sx :=
  let symbol := is.filterMap fun
    | .leaf .str a => some (Sx.str (spell a.tok))
    | _ => none
  let tree := if hasWord .extern is then .tagged "extern" (symbol ++ [tree]) else tree
  if hasWord .pub is then .tagged "pub" [tree] else tree

/-- What an item prints as. A foreign function's signature is written in the item itself. -/
def item (line : Text → Sx) (is : List Item) : Sx :=
  if hasWord .use is then
    .tagged (if is.any (isLeaf (.word .meta)) then "meta-use" else "use")
      [joined (path (afterLeaf (.keyword .use) is)).1]
  else if hasWord .impl is then impl is
  else documented line is <| marked is <|
    if hasWord .fn is then function "fn" is else (nodes is).head?.getD (.list [])

def file (is : List Item) : Sx :=
  let header := if hasWord .module is then
      [.tagged "header" (joined (path is.tail).1 :: of .limits is)] else []
  .tagged "module" (header ++ of .item is)

end TreeForm

end Stilt.Grammar
