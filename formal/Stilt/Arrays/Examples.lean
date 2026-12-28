import Stilt.Arrays.Negative

/-!
# Arrays on the Reference's examples
-/

namespace Stilt.Arrays.Examples

/-- A program that declares nothing. -/
def none' : Decls := ⟨[], [], [], [], [], [], [], []⟩

abbrev size (n : Int) : Ty := .value (.int .i64 n)
/-- `Array<i64, n>`, where `n` is a value parameter of the body. -/
abbrev sized : Column := .array (.other .i64) (.param "n")
abbrev three : Column := .array (.other .i64) (size 3)

def binds (xs : List Name) : List Pattern := xs.map .bind

/-! ## Patterns that fit -/

/-- Against an `Array<i64, 3>`, `[x, y, z]`, `[a, b, c, ..]`, `[a, ..]` and `[..]` fit, and `[x, y]`,
`[d, e, f, g, ..]` and `[first, ..rest]` are E0311 (generics.array-patterns). -/
example : ((Pattern.list (binds ["x", "y", "z"]) .exact).onColumn three).isSome = true := by decide
example : ((Pattern.list (binds ["a", "b", "c"]) .any).onColumn three).isSome = true := by decide
example : ((Pattern.list (binds ["a"]) .any).onColumn three).isSome = true := by decide
example : ((Pattern.list [] .any).onColumn three).isSome = true := by decide
example : ((Pattern.list (binds ["x", "y"]) .exact).onColumn three).isSome = false := by decide
example : ((Pattern.list (binds ["d", "e", "f", "g"]) .any).onColumn three).isSome = false := by decide
example : ((Pattern.list (binds ["first"]) (.bind "rest")).onColumn three).isSome = false := by decide

/-- Against an `Array<i64, n>` only `[..]` fits, and `[x, y]` and `[z, ..]` don't
(generics.array-patterns). -/
example : ((Pattern.list [] .any).onColumn sized).isSome = true := by decide
example : ((Pattern.list (binds ["x", "y"]) .exact).onColumn sized).isSome = false := by decide
example : ((Pattern.list (binds ["z"]) .any).onColumn sized).isSome = false := by decide

/-! ## Exhaustive arms -/

/-- Whether the arms `P` cover the columns `σs`. -/
def covers (σs : List Column) (P : Rows) : Bool :=
  match rowsOnColumns σs P with
  | some P' => exhaustive none' 40 P' (σs.map Column.type)
  | none => false

/-- `[0, ..]` and `[_, ..]` cover an `Array<i64, 3>`, and `[0, ..]` alone doesn't. As a list's, they
would leave the empty one (generics.array-exhaustiveness). -/
example : covers [three] [[.list [.int 0] .any], [.list [.wild] .any]] = true := by decide +kernel
example : covers [three] [[.list [.int 0] .any]] = false := by decide +kernel
example : covers [.other (.list .i64)] [[.list [.int 0] .any], [.list [.wild] .any]] = false := by decide +kernel

/-- `match (v, positive) { ([first, ..], true) => …, ([first, ..], false) => … }`: a pattern on an
array lines up with the column beside it (generics.array-exhaustiveness). -/
example : covers [three, .other .bool]
    [[.list (binds ["first"]) .any, .bool true], [.list (binds ["first"]) .any, .bool false]] = true := by
  decide +kernel

/-- Arrays in an array: `[[a, b], ..]` covers an `Array<Array<i64, 2>, 3>`. -/
example : covers [.array (.array (.other .i64) (size 2)) (size 3)]
    [[.list [.list (binds ["a", "b"]) .exact] .any]] = true := by decide +kernel

/-- An array of `Never` has no value unless its size is 0, so no arm is needed for one of size 3,
and one is for size 0 or a size `n` (generics.array-exhaustiveness and
patterns.types-without-values). -/
example : covers [.array (.other .never) (size 3)] [] = true := by decide +kernel
example : covers [.array (.other .never) (size 0)] [] = false := by decide +kernel
example : covers [.array (.other .never) (.param "n")] [] = false := by decide +kernel

/-! ## Sizes -/

/-- `Array<i64, -1>` is E0347 where it is written, at any depth. `Grid<-1>`, for
`type Grid<k: i64> = { cells: Array<i64, k> }`, is not, and its `cells` have no value, so a `match`
on them needs no arm (generics.array-sizes). -/
example : (Ty.array .i64 (-1)).negativeSizes = [-1] := by decide
example : (Ty.list (Ty.array .i64 (-1))).negativeSizes = [-1] := by decide
example : (Ty.array .i64 0).negativeSizes = [] := by decide
example : (Ty.record "Grid" [size (-1)]).negativeSizes = [] := by decide

/-- The type of `cells` in a `Grid<k>`. -/
def cells : Ty := .record arrayItem [.i64, .param "k"]
example : cells.substTys [("k", size (-1))] = .array .i64 (-1) := by rfl
example : covers [Column.of (cells.substTys [("k", size (-1))])] [] = true := by decide +kernel

end Stilt.Arrays.Examples
