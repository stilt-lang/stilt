import Stilt.Staging.Derive

/-!
# Types that a function may reflect on, and types that it may not

A list of records has a shape at each part, so the check accepts it, and a function that counts
the integers of a value counts them. A record with a function is rejected at the function type,
unless the record has an impl of the guard, which the function then calls in place of the shape
(meta.types-without-shape, meta.reflects). A recursive type holds itself, and the walk visits it
once.
-/

namespace Stilt.Staging.ReflectExamples

private def point : RecordDecl := ⟨"Point", [("x", .i64), ("y", .i64)], [], []⟩

/-- `type Button = { label: str, press: fn() -> () }`. -/
private def button : RecordDecl := ⟨"Button", [("label", .str), ("press", .fn [] .unit Row.pure)], [], []⟩

/-- `type Tree = | Leaf(i64) | Node(List<Tree>)`. -/
private def tree : VariantDecl :=
  { name := "Tree", ctors := [("Leaf", [.i64]), ("Node", [.list (.variant "Tree" [])])], typeParams := [] }

private def decls : Decls where
  records := [point, button]
  variants := [tree]
  functions := []
  impls := []
  traits := []
  traitImpls := []
  effects := []

private def noGuard : Ty → Bool := fun _ => false

example : walk decls.shapeParts noGuard 10 [.list (.record "Point" [])] [] = some none := by decide +kernel

/-- The type that the message of E0350 names is the function's. -/
example : walk decls.shapeParts noGuard 10 [.list (.record "Button" [])] [] = some (some (.fn [] .unit Row.pure)) := by
  decide +kernel

/-- With an impl of the guard, `Button` and what it holds are skipped. -/
example : walk decls.shapeParts (· == .record "Button" []) 10 [.list (.record "Button" [])] [] = some none := by
  decide +kernel

example : walk decls.shapeParts noGuard 10 [.variant "Tree" []] [] = some none := by decide +kernel

/-- `View`, `Shared` and a type parameter have no shape. -/
example : (Ty.view .str).shape decls = none ∧ (Ty.shared .i64).shape decls = none ∧
    (Ty.param "T").shape decls = none := ⟨rfl, rfl, rfl⟩

/-- How many integers a value holds, a `Button` counted as one. -/
private def count : Derived Nat where
  own τ := if τ = .record "Button" [] then some fun _ => 1 else none
  combine S _ rs := match S with
    | .int _ => 1
    | _ => rs.sum

private def leaf (n : Int) : Value := .variant "Tree" "Leaf" [.int n]

example : count.run decls 6 (.variant "Tree" [])
    (.variant "Tree" "Node" [.list [leaf 1, .variant "Tree" "Node" [.list [leaf 2]]]]) = some 2 := by
  decide +kernel

/-- A `Button` is counted through its impl, though it holds a function. -/
example : count.run decls 6 (.list (.record "Button" [])) (.list [.unit]) = some 1 := by decide +kernel

end Stilt.Staging.ReflectExamples
