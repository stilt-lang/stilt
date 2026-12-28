import Stilt.Unreachable.Arms

/-!
# Unreachable arms

The arms that the suite's tests of patterns.unreachable-arms and expressions.if-let-always report
and those they don't, decided by `Arm.neverMatches` and `exhaustive`. Each function's name is that
of the test's function.
-/

namespace Stilt.Examples.Unreachable

/-- `type Color = | Red | Green` and `type Tree = | Leaf | Node(Tree, i64)`, with
`type P = { x: bool, y: i64 }`. -/
private def decls : Decls :=
  ⟨[⟨"P", [("x", .bool), ("y", .i64)], [], []⟩],
    [⟨"Color", [("Red", []), ("Green", [])], [], []⟩,
      ⟨"Tree", [("Leaf", []), ("Node", [.variant "Tree" [], .i64])], [], []⟩,
      ⟨"Opt", [("Some", [.i64]), ("None", [])], [], []⟩], [], [], [], [], [], []⟩

/-- An arm of a pattern. -/
private def arm (p : Pattern) : Arm := ⟨p, p.binders, none, .unit⟩

/-- An arm with a guard. -/
private def guarded (p : Pattern) : Arm := ⟨p, p.binders, some (.bool true), .unit⟩

/-- Whether the arms after the first ones never match, each after all those before it. -/
private def reported (τ : Ty) (arms : List Arm) : List Bool :=
  (List.range arms.length).map fun i =>
    ((arms[i]?).map (Arm.neverMatches decls 12 (arms.take i) τ)).getD false

private def red : Pattern := .variant "Color" "Red" []
private def green : Pattern := .variant "Color" "Green" []
private def some (p : Pattern) : Pattern := .variant "Opt" "Some" [p]
private def none : Pattern := .variant "Opt" "None" []
private def one : Pattern := .const "ONE" (.int 1)

/-- `after_wildcard`: `4` after `_`. -/
example : reported .i64 [arm .wild, arm (.int 4)] = [false, true] := by decide

/-- `after_alternatives`: `Red` after `Red | Green`. -/
example : reported (.variant "Color" []) [arm (.or red green), arm red] = [false, true] := by decide

/-- `covered_by_rows`: `(true, true)` after rows that cover it together, none of them alone more
than the others leave. -/
example : reported (.tuple [.bool, .bool]) [arm (.tuple [.bool true, .wild]),
    arm (.tuple [.wild, .bool true]), arm (.tuple [.bool false, .bool false]),
    arm (.tuple [.bool true, .bool true])] = [false, false, false, true] := by decide

/-- `constant_after_wildcard`: the constant is read as `_`, and the guard makes no later arm
unreachable. -/
example : reported .i64 [guarded (.bind "x"), arm .wild, arm one] = [false, false, true] := by decide

/-- `literal_after_constant`: `1` after the constant `ONE`, whose value is 1, isn't reported. -/
example : reported .i64 [arm one, arm (.int 1), arm .wild] = [false, false, false] := by decide

/-- `after_all`: `Some(ONE)` after `Some(_)` and `None`. -/
example : reported (.variant "Opt" []) [arm (some .wild), arm none, arm (some one)] =
    [false, false, true] := by decide

/-- `constants_twice`, which reports nothing, and `literals_twice`, which reports the second. -/
example : reported (.variant "Opt" []) [arm (some one), arm (some one), arm .wild] =
      [false, false, false] ∧
    reported (.variant "Opt" []) [arm (some (.int 1)), arm (some (.int 1)), arm .wild] =
      [false, true, false] := by decide

/-- `after_guards`: guards cover nothing, so the last arm isn't reported. -/
example : reported .i64 [guarded (.bind "x"), guarded (.bind "x"), arm .wild] =
    [false, false, false] := by decide

/-- A variant type that holds itself: `Node(Node(_, _), _)` after `Node(_, 1)` is not reported, and
after `Node(_, _)` it is, though neither set of arms is exhaustive. -/
example :
    let node p q := arm (.variant "Tree" "Node" [p, q])
    let deep : Pattern := .variant "Tree" "Node" [.wild, .wild]
    reported (.variant "Tree" []) [node .wild (.int 1), node deep .wild] = [false, false] ∧
      reported (.variant "Tree" []) [node .wild .wild, node deep .wild] = [false, true] := by decide

/-- Records, by their fields, and lists, by their lengths: `[_, _]` after `[_, ..]`, and `[..]`
after `[]` and `[_, ..]`. -/
example : reported (.record "P" []) [arm (.record "P" [("x", .bool true)]),
      arm (.record "P" [("y", .int 2), ("x", .bool true)]), arm (.record "P" [("y", .int 2)])] =
      [false, true, false] ∧
    reported (.list .i64) [arm (.list [.wild] .any), arm (.list [.wild, .wild] .exact),
      arm (.list [] .exact), arm (.list [] .any)] = [false, true, false, true] := by decide

/-- A type without values: no arm on a `Never` can match (patterns.types-without-values). -/
example : reported .never [arm .wild] = [true] := by decide

/-- What the report means for `after_wildcard`: the `match` with the arm is the `match` without it,
whatever the arm would run. -/
example (hD : decls.WellFormed) (η : REnv) (n : Int) (hn : IntTy.i64.Contains n) (body : Expr)
    (run : Expr → Eval Copy.State Value) :
    Eval.select Copy.memory run [arm .wild, ⟨.int 4, [], Option.none, body⟩] (.int n) =
      Eval.select Copy.memory run [arm .wild] (.int n) :=
  select_neverMatches hD (fuel := 2) (before := [arm .wild]) (after := [])
    (arm := ⟨.int 4, [], Option.none, body⟩) (η := η) (.int (by decide)) (by rfl) (.int hn)
    Copy.memory run

/-! ## expressions.if-let-always -/

/-- Whether an `if let` of the pattern always matches. -/
private def always (τ : Ty) (p : Pattern) : Bool :=
  exhaustive decls 12 (armRows [arm p]) [τ]

/-- `if let x = xs.first()` always matches, `if let Some(x) = xs.first()` doesn't, nor does a
constant, and `if let (a, _) = t` does. -/
example : always (.variant "Opt" []) (.bind "x") = true ∧
    always (.variant "Opt" []) (some (.bind "x")) = false ∧ always .i64 one = false ∧
    always (.tuple [.i64, .bool]) (.tuple [.bind "a", .wild]) = true := by decide

end Stilt.Examples.Unreachable
