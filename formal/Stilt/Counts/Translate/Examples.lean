import Stilt.Counts.Examples
import Stilt.Counts.Translate.Program

/-!
# Translated programs, by example

A program that writes to a list which another variable holds, a sort in place through an `inout`
parameter, and a recursive function: each run over the heap prints what the calculus says. The sort
makes one list.
-/

namespace Stilt

namespace Counts

namespace Translate

namespace Examples

open Counts.Examples (objects never always)

/-- A program without types of its own. -/
def program (fns : List FnDecl) (main : Expr) : Program :=
  ⟨⟨[], [], fns, [], [], [], [], []⟩, main, .pure, {}, {}⟩

def i64 : Ty := .int .i64

def ints : Ty := .list i64

def print (e : Expr) : Expr := .op (.world (.write false true)) [.op (.showInt .i64) [e]]

def add (a b : Expr) : Expr := .op (.arith .add .i64) [a, b]

/-- `var xs = [1, 2]`, `var ys = xs`, `xs[0] = 5`, then prints `ys[0]` and `xs[0]`. -/
def aliased : Program := program [] <|
  .varIn "xs" ints (.list i64 [.int 1, .int 2]) <| .varIn "ys" ints (.var "xs") <|
    .seq (.assign ⟨"xs", [.index (.int 0)]⟩ (.int 5)) <|
      .seq (print (.index (.var "ys") (.int 0))) (print (.index (.var "xs") (.int 0)))

/-- `fn sort(inout xs: List<i64>)`, by exchanges of neighbours. -/
def sort : FnDecl where
  name := "sort"
  typeParams := []
  rowParams := []
  params := [⟨.inout, "xs", ints, none⟩]
  result := .unit
  row := .pure
  body :=
    .varIn "i" i64 (.int 0) <|
      .while (.op (.compare .lt .i64) [.var "i", .op (.list .len) [.var "xs"]]) <|
      .seq (.varIn "j" i64 (.int 0) <|
        .while (.op (.compare .lt .i64) [add (.var "j") (.int 1), .op (.list .len) [.var "xs"]]) <|
          .seq (.if (.op (.compare .gt .i64)
              [.index (.var "xs") (.var "j"), .index (.var "xs") (add (.var "j") (.int 1))]) .unit
            (.letIn "t" i64 (.index (.var "xs") (.var "j")) <|
              .seq (.assign ⟨"xs", [.index (.var "j")]⟩
                (.index (.var "xs") (add (.var "j") (.int 1))))
                (.assign ⟨"xs", [.index (add (.var "j") (.int 1))]⟩ (.var "t")))
            .unit)
          (.assign ⟨"j", []⟩ (add (.var "j") (.int 1))))
      (.assign ⟨"i", []⟩ (add (.var "i") (.int 1)))

/-- `var xs = [3, 1, 2]`, `sort(inout xs)`, then prints each element. -/
def sorting : Program := program [sort] <|
  .varIn "xs" ints (.list i64 [.int 3, .int 1, .int 2]) <|
    .seq (.call (.fnRef "sort" [] []) [.inout ⟨"xs", []⟩] .unit) <|
      .seq (print (.index (.var "xs") (.int 0))) <| .seq (print (.index (.var "xs") (.int 1)))
        (print (.index (.var "xs") (.int 2)))

/-- `fn fact(n: i64) -> i64 { if n <= 1 { return 1 }; n * fact(n - 1) }`. -/
def fact : FnDecl where
  name := "fact"
  typeParams := []
  rowParams := []
  params := [⟨.let, "n", i64, none⟩]
  result := i64
  row := .pure
  body := .seq (.if (.op (.compare .le .i64) [.var "n", .int 1]) .unit (.return (.int 1)) .unit)
    (.op (.arith .mul .i64) [.var "n",
      .call (.fnRef "fact" [] []) [.value (.op (.arith .sub .i64) [.var "n", .int 1])] i64])

def factorial : Program := program [fact]
  (print (.call (.fnRef "fact" [] []) [.value (.int 5)] i64))

/-- What the translation of a program shows over the heap after `n` steps, and how many objects it
has made and left. -/
def ran (p : Program) (sched : Nat → Bool) (n : Nat) :
    Option ((Option Stop × Bool × World) × Nat × Nat) :=
  (compile p).map fun P => (shown (runs P sched n []), objects (runs P sched n []).2.mem)

example : ran aliased never 60 = some ((none, true, ⟨[1, 5], []⟩), 2, 0) := by decide +kernel
example : ran sorting never 600 = some ((none, true, ⟨[1, 2, 3], []⟩), 1, 0) := by decide +kernel
example : ran sorting always 600 = some ((none, true, ⟨[1, 2, 3], []⟩), 1, 0) := by decide +kernel
example : ran factorial never 120 = some ((none, true, ⟨[120], []⟩), 0, 0) := by decide +kernel

/-- `var xs = [1, 2]`, `var ys = xs`, `xs[0] = 5`, `print(xs[0])`, then `xs[2] = 7`, past the end,
with a `print` after it. -/
def past : Program := program [] <|
  .varIn "xs" ints (.list i64 [.int 1, .int 2]) <| .varIn "ys" ints (.var "xs") <|
    .seq (.assign ⟨"xs", [.index (.int 0)]⟩ (.int 5)) <|
      .seq (print (.index (.var "xs") (.int 0))) <|
      .seq (.assign ⟨"xs", [.index (.int 2)]⟩ (.int 7)) (print (.index (.var "ys") (.int 0)))

/-- `fn half(n: i64) -> i64 { assert n > 0; 100 / (n - 1) }`, called with 0 and with 1. -/
def half : FnDecl where
  name := "half"
  typeParams := []
  rowParams := []
  params := [⟨.let, "n", i64, none⟩]
  result := i64
  row := .pure
  body := .seq
    (.if (.op (.compare .gt .i64) [.var "n", .int 0]) .unit .unit (.op (.panic .assert) []))
    (.op (.arith .div .i64) [.int 100, .op (.arith .sub .i64) [.var "n", .int 1]])

def halved (n : Int) : Program :=
  program [half] (print (.call (.fnRef "half" [] []) [.value (.int n)] i64))

-- The panic comes after what was printed, and the two lists are still there.
example : ran past never 60 = some ((some (.panic .bounds), false, ⟨[5], []⟩), 2, 2) := by
  decide +kernel
example : ran (halved 0) never 60 = some ((some (.panic .assert), false, ⟨[], []⟩), 0, 0) := by
  decide +kernel
example : ran (halved 1) never 60 =
    some ((some (.panic .divideByZero), false, ⟨[], []⟩), 0, 0) := by decide +kernel
example : ran (halved 5) never 60 = some ((none, true, ⟨[25], []⟩), 0, 0) := by decide +kernel

-- A program with a string of its own is outside the fragment.
example : compile (program [] (.op (.world (.write false true)) [.op (.str "hi") []])) = none := rfl

end Examples

end Translate

end Counts

end Stilt
