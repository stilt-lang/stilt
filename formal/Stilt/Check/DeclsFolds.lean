import Stilt.Check.DeclsAccepted

/-!
# The folds at each type

`par.fold` and `Iter.fold` by the functions that the export declares for the types of each use
(`FnDecl.foldTreeAt`, `FnDecl.iterFoldAt`): `Program.check` takes them, at a view of a view's
elements too, where the generic function fails the checks of views. The rules of the two forms don't
tie the types of the declaration to those of the call (`TaskForm.parFoldAt`, `IterForm.foldAt`): a
call at another type has the rule and is refused by the typing of the call.
-/

namespace Stilt.Check.Folds

open Iter

private def raising : Row := ⟨true, some .str, [], [], none⟩

private def decls : Decls :=
  ⟨[⟨iterName, [("next", Ty.iterNext (.param "T"))], ["T"], []⟩],
    [⟨optionName, [("None", []), ("Some", [.param "T"])], ["T"], []⟩],
    [FnDecl.foldTreeAt "fold at i64" .i64, FnDecl.iterFoldAt "fold at i64 and str" .i64 .str raising,
      FnDecl.iterOf],
    [], [], [], [], []⟩

private def program (main : Expr) : Program := ⟨decls, main, raising, {}, {}⟩

private def ints : Expr := .list .i64 [.int 1, .int 2]

/-- `|a, b| a` of the type `fn(τ, σ) -> τ`, of the row `ρ`. -/
private def first (τ σ : Ty) (ρ : Row) : Expr :=
  .closure [⟨.let, "a", τ, none⟩, ⟨.let, "b", σ, none⟩] τ ρ (.var "a")

/-- `par.fold([1, 2], empty, |a, b| a)`, of `τ`s, by the function declared for `i64`. -/
private def folded (τ : Ty) (xs empty : Expr) : Expr :=
  .letIn "r" τ (.parFoldAtOf "fold at i64" "n" "d" "g" τ xs empty (first τ τ Row.pure)) .unit

/-- The same fold at `i64` is accepted. -/
example : (program (folded .i64 ints (.int 0))).check.toBool = true := by decide +kernel

/-- At `str`, `TaskForm.parFoldAt` holds of the form with `T₀` the type `i64`, and the call is
refused: it gives a list of `str` to a function of lists of `i64`. -/
example : TaskForm decls .parFold (.letIn "n" (.list .str) (.list .str []) (.letIn "d" .str (.op (.str "") [])
    (.letIn "g" (Ty.parFoldFn .str) (first .str .str Row.pure)
      (.if (.op (.compare .eq .i64) [.op (.list .len) [.var "n"], .int 0]) .str (.var "d")
        (Expr.foldTreeCallAt "fold at i64" .str (.var "n") (.var "g")))))) .str :=
  .parFoldAt (T₀ := .i64) rfl
example : (program (folded .str (.list .str []) (.op (.str "") []))).check.toBool = false := by decide +kernel

/-- `Iter.of([1, 2]).fold(init, |a, b| a)`, of results `τ`, by the function declared for `str`. -/
private def iterated (τ : Ty) (init : Expr) : Expr :=
  .letIn "r" τ (.try (.iterFoldAtOf "fold at i64 and str"
    [.value (.iterOf .of [.i64] [] [.value ints, .value (.int 0)] (Ty.iter .i64)), .value init,
      .value (first τ .i64 raising)] τ)) .unit

/-- A callback that may raise, at the types that the function is declared for, and at others. -/
example : (program (iterated .str (.op (.str "") []))).check.toBool = true := by decide +kernel
example : (program (iterated .bool (.bool true))).check.toBool = false := by decide +kernel

end Stilt.Check.Folds
