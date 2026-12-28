import Stilt.Counts.Translate.Examples

/-!
# Records, variants and `match`, translated, by example

A write at any depth changes the part where it is when nothing else holds what is on the way, and
copies what another variable holds. A `match` takes the first arm whose pattern matches. The numbers
of objects, which count the string of each integer printed, say which writes copied.
-/

namespace Stilt

namespace Counts

namespace Translate

namespace Examples

open Counts.Examples (never always)

def point : Ty := .record "Point" []

def line : Ty := .record "Line" []

def shape : Ty := .variant "Shape" []

def chain : Ty := .variant "Chain" []

/-- `type Point = { x: i64, y: i64 }`, `type Line = { from: Point, to: Point }`,
`type Shape = | Empty | Circle(i64) | Square(i64) | Box(i64, i64)` and
`type Chain = | End | Link(i64, Chain)`. -/
def typed (fns : List FnDecl) (main : Expr) : Program :=
  let p := program fns main
  { p with decls := { p.decls with
    records := [
      { name := "Point", fields := [("x", i64), ("y", i64)], typeParams := [] },
      { name := "Line", fields := [("from", point), ("to", point)], typeParams := [] }]
    variants := [
      { name := "Shape", typeParams := [],
        ctors := [("Empty", []), ("Circle", [i64]), ("Square", [i64]), ("Box", [i64, i64])] },
      { name := "Chain", typeParams := [], ctors := [("End", []), ("Link", [i64, chain])] }] } }

/-- `Point { y: y, x: x }`, whose fields are not written in the order of the declaration. -/
def at_ (x y : Int) : Expr := .record "Point" [] [("y", .int y), ("x", .int x)]

/-- `var l = Line { from: …, to: … }`, `var m = l` or `var m = 0`, `l.to.x = 9`, then prints
`l.to.x`, `l.to.y` and `l.from.x`, and `m.to.x` when `m` holds the line. -/
def moved (aliased : Bool) : Program := typed [] <|
  .varIn "l" line (.record "Line" [] [("from", at_ 1 2), ("to", at_ 3 4)]) <|
    .varIn "m" (if aliased then line else i64) (if aliased then .var "l" else .int 0) <|
      .seq (.assign ⟨"l", [.field "to", .field "x"]⟩ (.int 9)) <|
        .seq (print (.field (.field (.var "l") "to") "x")) <|
          .seq (print (.field (.field (.var "l") "to") "y")) <|
            .seq (print (.field (.field (.var "l") "from") "x"))
              (if aliased then print (.field (.field (.var "m") "to") "x") else .unit)

/-- `var grid = [[1, 2], [3, 4]]`, `grid[1][i] = 7`, then prints `grid[1][0]`. -/
def grid (i : Int) : Program := typed [] <|
  .varIn "grid" (.list ints)
      (.list ints [.list i64 [.int 1, .int 2], .list i64 [.int 3, .int 4]]) <|
    .seq (.assign ⟨"grid", [.index (.int 1), .index (.int i)]⟩ (.int 7))
      (print (.index (.index (.var "grid") (.int 1)) (.int 0)))

-- Nothing else holds the line: its three objects are all that is made.
example : ran (moved false) never 80 = some ("9\n4\n1\n", none, true, 6, 0) := by
  decide +kernel
-- Another variable holds it: the line and the point on the way are copied, the other point isn't.
example : ran (moved true) never 80 = some ("9\n4\n1\n3\n", none, true, 9, 0) := by
  decide +kernel
example : ran (grid 0) always 80 = some ("7\n", none, true, 4, 0) := by decide +kernel
example : ran (grid 2) never 80 = some ("", some (.panic .bounds), false, 3, 3) := by
  decide +kernel

/-- `fn area(s: Shape) -> i64 { match s { Empty => 0, Circle(r) | Square(r) => r * r,
Box(2, h) => h + h, Box(w, h) => w * h } }`. -/
def area : FnDecl where
  name := "area"
  typeParams := []
  rowParams := []
  params := [⟨.let, "s", shape, none⟩]
  result := i64
  row := .pure
  body := .match (.var "s") i64 [
    ⟨.variant "Shape" "Empty" [], [], none, .int 0⟩,
    ⟨.or (.variant "Shape" "Circle" [.bind "r"]) (.variant "Shape" "Square" [.bind "r"]), ["r"],
      none, .op (.arith .mul .i64) [.var "r", .var "r"]⟩,
    ⟨.variant "Shape" "Box" [.int 2, .bind "h"], ["h"], none, add (.var "h") (.var "h")⟩,
    ⟨.variant "Shape" "Box" [.bind "w", .bind "h"], ["w", "h"], none,
      .op (.arith .mul .i64) [.var "w", .var "h"]⟩]

def areaOf (C : Name) (sizes : List Int) : Expr :=
  print (.call (.fnRef "area" [] []) [.value (.variant "Shape" [] C (sizes.map .int))] i64)

def areas : Program := typed [area] <|
  .seq (areaOf "Empty" []) <| .seq (areaOf "Circle" [3]) <| .seq (areaOf "Square" [4]) <|
    .seq (areaOf "Box" [2, 5]) (areaOf "Box" [3, 5])

example : ran areas never 300 = some ("0\n9\n16\n10\n15\n", none, true, 10, 0) := by
  decide +kernel

/-- `fn total(c: Chain) -> i64 { match c { End => 0, Link(n, rest) => n + total(rest) } }`. -/
def total : FnDecl where
  name := "total"
  typeParams := []
  rowParams := []
  params := [⟨.let, "c", chain, none⟩]
  result := i64
  row := .pure
  body := .match (.var "c") i64 [
    ⟨.variant "Chain" "End" [], [], none, .int 0⟩,
    ⟨.variant "Chain" "Link" [.bind "n", .bind "rest"], ["n", "rest"], none,
      add (.var "n") (.call (.fnRef "total" [] []) [.value (.var "rest")] i64)⟩]

def link (n : Int) (rest : Expr) : Expr := .variant "Chain" [] "Link" [.int n, rest]

def totals : Program := typed [total] <|
  print (.call (.fnRef "total" [] [])
    [.value (link 1 (link 2 (link 3 (.variant "Chain" [] "End" []))))] i64)

example : ran totals always 200 = some ("6\n", none, true, 5, 0) := by decide +kernel

/-- `match Point { … } { Point { y, x } => … }` and `match (1, true) { (n, false) => …, … }`. -/
def parts : Program := typed [] <|
  .seq
    (.match (at_ 5 6) .unit [⟨.record "Point" [("y", .bind "b"), ("x", .bind "a")], ["b", "a"],
      none, .seq (print (.var "a")) (print (.var "b"))⟩])
    (.letIn "p" (.tuple [i64, .bool]) (.op .tuple [.int 1, .bool true]) <|
      .match (.var "p") .unit [
        ⟨.tuple [.bind "n", .bool false], ["n"], none, print (.var "n")⟩,
        ⟨.tuple [.int 2, .wild], [], none, print (.int 2)⟩,
        ⟨.wild, [], none, print (.int 3)⟩])

example : ran parts never 200 = some ("5\n6\n3\n", none, true, 5, 0) := by decide +kernel

/-! ## Programs outside the fragment -/

-- A guard, a pattern of a list, and a `loop` that would give an integer.
example : compile (typed [] (.match (.int 1) .unit [⟨.wild, [], some (.bool true), .unit⟩])) =
    none := by decide +kernel
example : compile (typed [] (.match (.list i64 []) .unit [⟨.list [] .exact, [], none, .unit⟩])) =
    none := by decide +kernel
example : compile (typed [] (.seq (print (.loop .break)) .unit)) = none := by decide +kernel
-- A program that doesn't have its types: a field that is no integer, and one that is missing.
example : compile (typed [] (.seq (.record "Point" [] [("x", .unit), ("y", .int 1)]) .unit)) =
    none := by decide +kernel
example : compile (typed [] (.seq (.record "Point" [] [("x", .int 1)]) .unit)) = none := by
  decide +kernel

end Examples

end Translate

end Counts

end Stilt
