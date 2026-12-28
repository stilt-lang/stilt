import Stilt.Coverage.Message

/-!
# The algorithm on each kind of pattern

For each constructor of the table of patterns.algorithm, arms that cover their type and arms that
don't, with the pattern that a message shows, and arms that can never match. The programs are those
of the conformance suite's `patterns/exhaustive_constructors.lt`, `patterns/list_lengths.lt`,
`patterns/guards_and_constants.lt` and `patterns/uninhabited_fields.lt`, or small ones like them.
-/

namespace Stilt.Coverage.Examples

/-- `type Shape = | Circle(i64) | Rect(i64, i64) | Dot`. -/
private def shape : VariantDecl :=
  { name := "Shape", ctors := [("Circle", [.i64]), ("Rect", [.i64, .i64]), ("Dot", [])], typeParams := [] }

/-- The prelude's `Option<T>`. -/
private def option : VariantDecl :=
  { name := "Option", ctors := [("None", []), ("Some", [.param "T"])], typeParams := ["T"] }

/-- `type Loop = | Loop(Loop)`, which has no values. -/
private def loop : VariantDecl :=
  { name := "Loop", ctors := [("Loop", [.variant "Loop" []])], typeParams := [] }

/-- `type Point = { x: bool, y: bool }`. -/
private def point : RecordDecl :=
  { name := "Point", fields := [("x", .bool), ("y", .bool)], typeParams := [] }

private def D : Decls := ⟨[point], [shape, option, loop], [], [], [], [], [], []⟩

private def arms (ps : List Pattern) : List Arm := ps.map fun p => ⟨p, p.binders, none, .unit⟩

/-- The arms leave no value of the type. -/
private abbrev Covers (τ : Ty) (ps : List Pattern) : Prop := uncovered D τ (arms ps) = .no

/-- The pattern that the message shows for arms that leave a value. -/
private def missed (τ : Ty) (ps : List Pattern) : Option Pattern :=
  match uncovered D τ (arms ps) with
  | .yes [w] => some w.shown
  | _ => none

/-- Which arms can never match, by position. -/
private def dead (τ : Ty) (ps : List Pattern) : List Nat :=
  (List.range ps.length).filter fun i => unreachable D τ ((arms ps).take i) (ps.getD i .wild)

private def opt (τ : Ty) : Ty := .variant "Option" [τ]
private def none' : Pattern := .variant "Option" "None" []
private def some' (p : Pattern) : Pattern := .variant "Option" "Some" [p]
private def shapeT : Ty := .variant "Shape" []
private def circle (p : Pattern) : Pattern := .variant "Shape" "Circle" [p]
private def rect (p q : Pattern) : Pattern := .variant "Shape" "Rect" [p, q]
private def dot : Pattern := .variant "Shape" "Dot" []
private def t : Pattern := .bool true
private def f : Pattern := .bool false

/-- Variants, and what is missing inside one. -/
example : Covers shapeT [circle .wild, rect .wild .wild, dot] ∧
    missed shapeT [circle .wild, dot] = some (rect .wild .wild) ∧
    missed shapeT [circle (.int 0), rect .wild .wild, dot] = some (circle .wild) ∧
    Covers (opt (opt .bool)) [none', some' none', some' (some' t), some' (some' f)] ∧
    missed (opt (opt .bool)) [none', some' none', some' (some' t)] = some (some' (some' f)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `bool`, `()`, tuples and `|`. -/
example : Covers .bool [t, f] ∧ missed .bool [t] = some f ∧ Covers .unit [.unit] ∧
    Covers (.tuple [.bool, .bool]) [.tuple [t, .wild], .tuple [.wild, t], .tuple [f, f]] ∧
    missed (.tuple [.bool, .bool]) [.tuple [t, .wild], .tuple [.wild, t]] = some (.tuple [f, f]) ∧
    Covers (.tuple [.bool, .bool]) [.tuple [.or t f, t], .tuple [.wild, f]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Records, with every field and with `..`, which leaves fields out of the pattern. -/
example : Covers (.record "Point" []) [.record "Point" [("y", t)], .record "Point" [("x", .wild), ("y", f)]] ∧
    missed (.record "Point" []) [.record "Point" [("y", t)], .record "Point" [("x", t)]] =
      some (.record "Point" [("x", f), ("y", f)]) := ⟨rfl, rfl⟩

/-- Lists, by their lengths, with a rest that binds or not. -/
example : Covers (.list .bool) [.list [] .exact, .list [t] .any, .list [f] .exact, .list [f, .wild] (.bind "r")] ∧
    missed (.list .bool) [.list [.wild] .any] = some (.list [] .exact) ∧
    missed (.list .bool) [.list [] .exact, .list [.wild] .exact] = some (.list [.wild, .wild] .any) ∧
    dead (.list .bool) [.list [.wild] .any, .list [t, .wild] .exact, .list [] .any] = [1] := ⟨rfl, rfl, rfl, rfl⟩

/-- Integers and strings, which only `_` or a binding covers. -/
example : missed .i64 [.int 0, .int 1] = some .wild ∧ Covers .i64 [.int 0, .bind "n"] ∧
    missed .str [.str "a"] = some .wild ∧ dead .i64 [.int 0, .int 1, .int 0, .wild, .int 2] = [2, 4] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Types without values: a constructor that can build none needs no arm, and an arm for it never
matches. A `List<Never>` has the empty list alone. -/
example : Covers (opt .never) [none'] ∧ dead (opt .never) [none', some' .wild] = [1] ∧
    Covers .never [] ∧ Covers (.variant "Loop" []) [] ∧ Covers (.tuple [.i64, .never]) [] ∧
    missed (.list .never) [] = some (.list [] .any) ∧ Covers (.list .never) [.list [] .exact] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An arm with a guard, or with a constant, leaves the values that it matches
(patterns.guards-and-constants), and a constant counts as `_` for its own arm. -/
example : uncovered D .bool [⟨.wild, [], some (.bool true), .unit⟩] = .yes [.wild] ∧
    missed .i64 [.const "ZERO" (.int 0)] = some .wild ∧
    dead .i64 [.const "ZERO" (.int 0), .int 0, .wild, .const "ZERO" (.int 0)] = [3] := ⟨rfl, rfl, rfl⟩

end Stilt.Coverage.Examples
