import Stilt.Inference.Examples

/-!
# Inference of matches and record literals on examples
-/

namespace Stilt.Inference.MatchExamples

open Examples (param noRow row int text call fn typed undecided fails)

/-- `Option<T>`, `type Shape = | Circle(f64) | Dot`, `type User = { name: str, age: i64 }`,
`type Box<T> = { v: T }`, `type Tag<T> = { n: i64 }` and `type Bag<T> = { entries: List<T> }`. -/
def items : Sigs where
  fn _ := none
  record R :=
    if R = "User" then some ⟨"User", [("name", .str), ("age", .i64)], [], []⟩
    else if R = "Box" then some ⟨"Box", [("v", .param "T")], ["T"], []⟩
    else if R = "Tag" then some ⟨"Tag", [("n", .i64)], ["T"], []⟩
    else if R = "Bag" then some ⟨"Bag", [("entries", .list (.param "T"))], ["T"], []⟩
    else none
  variant T :=
    if T = optionName then some ⟨optionName, [("None", []), ("Some", [.param "T"])], ["T"], []⟩
    else if T = "Shape" then some ⟨"Shape", [("Circle", [.float .f64]), ("Dot", [])], [], []⟩
    else none

/-- The answer for a body in a function with the parameters `Γ`, whose result is expected to be `h`. -/
def of (Γ : List (Name × Ty)) (h : Option Ty) (t : Term) : Answer :=
  answer items ⟨[], fun _ _ => False, fun _ _ => False, []⟩ (Γ.map fun p => (p.1, ⟨p.2, false⟩))
    (.body noRow .unit) h t

/-- `match e { p => b, … }`. -/
abbrev on (e : Term) (as : List (Pattern × Term)) : Term :=
  .match 1 e (as.foldr (fun a as => .cons a.1 a.2 as) .nil)

/-- `R { f: e, … }`, at 2. -/
abbrev record (R : Name) (fs : List (Name × Term)) : Term := .record 2 R (fs.map Prod.fst) (row (fs.map Prod.snd))

abbrev some' (p : Pattern) : Pattern := .variant optionName "Some" [p]
abbrev none' : Pattern := .variant optionName "None" []
abbrev optional (τ : Ty) : Ty := .variant optionName [τ]

/-! ## The arms' type -/

/-- `match b { true => 1, false => "no" }` is an error at `"no"`, checked against the first arm's type
or against the expected type, and an arm of type `Never` agrees with any, wherever it is
(patterns.arm-types). -/
example : fails (fun | .mismatch (.const (.str _)) _ .str => true | _ => false)
    (of [("b", .bool)] none (on (.var "b") [(.bool true, int 1), (.bool false, text)])) = true := by decide +kernel
example : fails (fun | .mismatch (.const (.str _)) .i64 .str => true | _ => false)
    (of [("b", .bool)] (some .i64) (on (.var "b") [(.bool true, int 1), (.bool false, text)])) = true := by
  decide +kernel
example : typed .i64 (of [("b", .bool)] none (on (.var "b") [(.bool true, int 1), (.bool false, .stop)])) = true := by
  decide +kernel
example : typed .str (of [("o", optional .str)] none
    (on (.var "o") [(none', .stop), (some' (.bind "s"), .var "s")])) = true := by decide +kernel

/-- A guard is a `bool`: `Some(n) if n => 1` with `n: i64` is an error at the guard
(patterns.guards). -/
example : fails (fun | .mismatch (.var "n") .bool .i64 => true | _ => false)
    (of [("o", optional .i64)] none (.match 1 (.var "o") (.guarded (some' (.bind "n")) (.var "n") (int 1)
      (.cons .wild (int 0) .nil)))) = true := by decide +kernel

/-! ## The types of a pattern's names -/

/-- The names of a pattern have the types of the parts that they match (patterns.pattern-types), so
`match s { Circle(r) => r, Dot => 0.0 }` is an `f64`. -/
example : typed (.float .f64) (of [("s", .variant "Shape" [])] none
    (on (.var "s") [(.variant "Shape" "Circle" [.bind "r"], .var "r"), (.variant "Shape" "Dot" [], Examples.two)])) =
      true := by decide +kernel

/-- A form that the values of the type can't have is an error: a tuple pattern on an `i64`, and a
string's on one. A variant's pattern gives as many payload patterns as it has fields. -/
example : fails (fun | .wrong (.match ..) => true | _ => false)
    (of [("n", .i64)] none (on (.var "n") [(.tuple [.bind "a", .bind "b"], int 1)])) = true := by decide +kernel
example : fails (fun | .mismatch (.match ..) .i64 .str => true | _ => false)
    (of [("n", .i64)] none (on (.var "n") [(.str "s", int 1), (.wild, int 0)])) = true := by decide +kernel
example : fails (fun | .wrong (.match ..) => true | _ => false)
    (of [("o", optional .i64)] none (on (.var "o") [(some' (.tuple []), int 1), (.variant optionName "Some"
      [.bind "a", .bind "b"], int 0)])) = true := by decide +kernel

/-- A pattern gives a type that isn't known yet its form: `|o| match o { Some(n) => n, None => 0 }` is
an `fn(Option<i64>) -> i64`, and `|p| match p { (a, b) => 1 }` leaves the types of the pair's parts
undecided. The Reference places those errors at `a` and at `b` (types.undecided-type-location), and
the model at the closure, since its patterns have no positions. -/
example : typed (.fn [(.let, optional .i64)] .i64 noRow) (of [] none
    (fn 5 "o" (on (.var "o") [(some' (.bind "n"), .var "n"), (none', int 0)]))) = true := by decide +kernel
example : undecided [5] (of [] none
    (fn 5 "p" (on (.var "p") [(.tuple [.bind "a", .bind "b"], int 1)]))) = true := by decide +kernel

/-! ## Record literals -/

/-- A field's expression is checked against the field's type, so `User { name: "s", age: "s" }` is an
error at the second `"s"` (types.expected-types). A field left out, or given twice, is an error of
the literal (expressions.struct-literal-fields). -/
example : typed (.record "User" []) (of [] none (record "User" [("age", int 36), ("name", text)])) = true := by
  decide +kernel
example : fails (fun | .mismatch (.const (.str _)) .i64 .str => true | _ => false)
    (of [] none (record "User" [("name", text), ("age", text)])) = true := by decide +kernel
example : fails (fun | .wrong (.record ..) => true | _ => false)
    (of [] none (record "User" [("age", int 36)])) = true := by decide +kernel
example : fails (fun | .wrong (.record ..) => true | _ => false)
    (of [] none (record "User" [("age", int 36), ("age", int 1)])) = true := by decide +kernel

/-- Each literal of a generic record takes type arguments of its own (types.no-type-arguments): `Box {
v: 1 }` is a `Box<i64>`, and a `Box<u8>` where one is expected. One that no field decides is E0312 at
the literal (types.undecided-type-location). -/
example : typed (.record "Box" [.i64]) (of [] none (record "Box" [("v", int 1)])) = true := by decide +kernel
example : typed (.record "Box" [.int .u8]) (of [] (some (.record "Box" [.int .u8])) (record "Box" [("v", int 1)])) =
    true := by decide +kernel
example : undecided [2] (of [] none (record "Tag" [("n", int 1)])) = true := by decide +kernel

/-- `Bag { entries: [] }` is an error at `Bag`, at 2, which introduces the type that the one of `[]`,
at 3, becomes: the first in source order of the two (types.undecided-type-location). -/
example : undecided [2] (of [] none (record "Bag" [("entries", .list 3 .nil)])) = true := by decide +kernel

end Stilt.Inference.MatchExamples
