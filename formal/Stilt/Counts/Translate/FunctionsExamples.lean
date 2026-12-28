import Stilt.Counts.Translate.LoopsExamples

/-!
# Function values, translated, by example

A closure is an object that shares what it captured, and the machine calls its body by its number.
-/

namespace Stilt

namespace Counts

namespace Translate

namespace Examples

open Counts.Examples (never always)

def fnTy (ps : List Ty) (τ : Ty) : Ty := .fn (ps.map fun σ => (.let, σ)) τ .pure

/-- `|x: i64| body`. -/
def lam (x : Name) (σ τ : Ty) (body : Expr) : Expr := .closure [⟨.let, x, σ, none⟩] τ .pure body

def app (f : Expr) (a : Expr) (τ : Ty) : Expr := .call f [.value a] τ

/-- `var n = 1`, `let f = |x| x + n`, `n = 10`, `print(f(5))`, `print(n)`. -/
def captured : Program := program [] <|
  .varIn "n" i64 (.int 1) <|
    .letIn "f" (fnTy [i64] i64) (lam "x" i64 i64 (add (.var "x") (.var "n"))) <|
      .seq (.assign ⟨"n", []⟩ (.int 10)) <|
        .seq (print (app (.var "f") (.int 5) i64)) (print (.var "n"))

/-- `fn double(n: i64) -> i64 { n + n }`. -/
def double : FnDecl where
  name := "double"
  typeParams := []
  rowParams := []
  params := [⟨.let, "n", i64, none⟩]
  result := i64
  row := .pure
  body := add (.var "n") (.var "n")

/-- `fn each(xs: List<i64>, f: (i64) -> i64) -> List<i64>`. -/
def each : FnDecl where
  name := "each"
  typeParams := []
  rowParams := []
  params := [⟨.let, "xs", ints, none⟩, ⟨.let, "f", fnTy [i64] i64, none⟩]
  result := ints
  row := .pure
  body := .varIn "out" ints (.list i64 []) <|
    .seq (.for "x" i64 (.var "xs") (.assign ⟨"out", []⟩
      (.op (.list .push) [.move "out", app (.var "f") (.var "x") i64]))) (.move "out")

/-- `each([1, 2], double)` and `each([1, 2], |x| xs.len() + x)`, where `xs` is a list of three. -/
def mapped : Program := program [double, each] <|
  .letIn "xs" ints (.list i64 [.int 7, .int 8, .int 9]) <|
    .seq (one (.fnRef "double" [] []))
      (one (lam "x" i64 i64 (add (.op (.list .len) [.var "xs"]) (.var "x"))))
where
  one (f : Expr) : Expr :=
    say (.op .showValue [.call (.fnRef "each" [] [])
      [.value (.list i64 [.int 1, .int 2]), .value f] ints])

/-- `let adder = |a| |b| a + b`, `print(adder(3)(4))`. -/
def curried : Program := program [] <|
  .letIn "adder" (fnTy [i64] (fnTy [i64] i64))
    (lam "a" i64 (fnTy [i64] i64) (lam "b" i64 i64 (add (.var "a") (.var "b")))) <|
    print (app (app (.var "adder") (.int 3) (fnTy [i64] i64)) (.int 4) i64)

/-- `var total = 1`, `let bump = |inout n: i64| { n = n + 5 }`, `bump(inout total)`. -/
def bumped : Program := program [] <|
  .varIn "total" i64 (.int 1) <|
    .letIn "bump" (.fn [(.inout, i64)] .unit .pure)
      (.closure [⟨.inout, "n", i64, none⟩] .unit .pure
        (.assign ⟨"n", []⟩ (add (.var "n") (.int 5)))) <|
      .seq (.call (.var "bump") [.inout ⟨"total", []⟩] .unit) (print (.var "total"))

-- The closure holds the 1 that `n` was when the closure was made (expressions.capture).
example : ran captured never 100 = some ("6\n10\n", none, true, 3, 0) := by decide +kernel
example : ran mapped never 300 = some ("[2, 4]\n[4, 5]\n", none, true, 13, 0) := by
  decide +kernel
example : ran mapped always 300 = some ("[2, 4]\n[4, 5]\n", none, true, 13, 0) := by
  decide +kernel
example : ran curried never 100 = some ("7\n", none, true, 3, 0) := by decide +kernel
example : ran bumped never 100 = some ("6\n", none, true, 2, 0) := by decide +kernel

end Examples

end Translate

end Counts

end Stilt
