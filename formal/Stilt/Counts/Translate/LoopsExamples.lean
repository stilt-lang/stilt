import Stilt.Counts.Translate.StringsExamples

/-!
# Loops, translated, by example

A `for` holds its list, so a change to the variable that the list came from changes nothing of the
turns that follow. `break` and `continue` leave nothing behind.
-/

namespace Stilt

namespace Counts

namespace Translate

namespace Examples

open Counts.Examples (never always)

/-- `for i in a..b`, or `a..=b`. -/
def range (closed : Bool) (a b : Int) : Expr := .op (.list (.range closed)) [.int a, .int b]

def when (c a : Expr) : Expr := .if c .unit a .unit

def same (a b : Expr) : Expr := .op (.compare .eq .i64) [a, b]

/-- `for i in 0..=9 { if i == 1 { continue }; if i == 4 { break }; print(i) }`. -/
def skips : Program := program [] <|
  .for "i" i64 (range true 0 9) <| .seq (when (same (.var "i") (.int 1)) .continue) <|
    .seq (when (same (.var "i") (.int 4)) .break) (print (.var "i"))

/-- `var xs = ["a", "b"]`, `for x in xs { xs.push(x + "!") }`, then prints `xs`. -/
def grows : Program := program [] <|
  .varIn "xs" (.list .str) (.list .str [str "a", str "b"]) <|
    .seq (.for "x" .str (.var "xs") (.assign ⟨"xs", []⟩
      (.op (.list .push) [.move "xs", .op .concat [.var "x", str "!"]])))
      (say (.op .showValue [.var "xs"]))

/-- `fn find(xs: List<i64>, y: i64) -> i64`, the first position of `y`, whose last expression is a
`loop` without a `break`. -/
def find : FnDecl where
  name := "find"
  typeParams := []
  rowParams := []
  params := [⟨.let, "xs", ints, none⟩, ⟨.let, "y", i64, none⟩]
  result := i64
  row := .pure
  body := .varIn "i" i64 (.int 0) <| .loop <|
    .seq (when (same (.index (.var "xs") (.var "i")) (.var "y")) (.return (.var "i")))
      (.assign ⟨"i", []⟩ (add (.var "i") (.int 1)))

/-- `print(find([5, 7, 9], y))`. -/
def found (y : Int) : Program := program [find] <|
  print (.call (.fnRef "find" [] [])
    [.value (.list i64 [.int 5, .int 7, .int 9]), .value (.int y)] i64)

/-- `for i in 0..3 { let b: u8 = i; print(b) }`: the bounds are `u8`s. -/
def small : Program := program [] <|
  .for "i" (.int .u8) (range false 0 3) (say (.op (.showInt .u8) [.var "i"]) false)

example : ran skips never 200 = some ("0\n2\n3\n", none, true, 4, 0) := by decide +kernel
example : ran grows never 200 =
    some ("[\"a\", \"b\", \"a!\", \"b!\"]\n", none, true, 10, 0) := by decide +kernel
example : ran grows always 200 = ran grows never 200 := by decide +kernel
example : ran (found 9) never 200 = some ("2\n", none, true, 2, 0) := by decide +kernel
example : ran (found 1) never 200 = some ("", some (.panic .bounds), false, 1, 1) := by
  decide +kernel
example : ran small never 200 = some ("012", none, true, 4, 0) := by decide +kernel

end Examples

end Translate

end Counts

end Stilt
