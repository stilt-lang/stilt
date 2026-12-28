import Stilt.Counts.Translate.PartsExamples

/-!
# Strings and integers of every type, translated, by example

A string is an object of its bytes, which a copy shares and an operation of strings makes anew. An
integer is a word at each type, and an operation out of its type's range panics as the calculus
says.
-/

namespace Stilt

namespace Counts

namespace Translate

namespace Examples

open Counts.Examples (never always)

def str (s : String) : Expr := .op (.str s) []

def say (e : Expr) (newline : Bool := true) : Expr := .op (.world (.write false newline)) [e]

/-- `let s = "né"`, `let t = s`, `print("${s}, ${t.len()}!")`, whose bytes are three. -/
def greeting : Program := program [] <|
  .letIn "s" .str (str "né") <| .letIn "t" .str (.var "s") <|
    say (.op .concat [.var "s", str ", ", .op (.showInt .i64) [.op .len [.var "t"]], str "!"])

/-- `fn kind(s: str) -> i64 { match s { "" => 0, "a" | "b" => 1, _ => 2 } }`. -/
def kind : FnDecl where
  name := "kind"
  typeParams := []
  rowParams := []
  params := [⟨.let, "s", .str, none⟩]
  result := i64
  row := .pure
  body := .match (.var "s") i64
    [⟨.str "", [], none, .int 0⟩, ⟨.or (.str "a") (.str "b"), [], none, .int 1⟩,
      ⟨.wild, [], none, .int 2⟩]

def kinds : Program := program [kind] <| .seq (one "") <| .seq (one "b") (one "né")
where one (s : String) : Expr := print (.call (.fnRef "kind" [] []) [.value (str s)] i64)

/-- Prints a pair, whether two points are equal, and whether one list comes before another. -/
def compared : Program := typed [] <|
  .seq (say (.op .showValue [.op .tuple [.int 1, str "a"]]) false) <|
    .seq (say (.op .showBool [.op (.structural .eq []) [at_ 1 2, at_ 1 2]])) <|
      say (.op .showBool [.op (.structural .lt [])
        [.list .str [str "a", str "b"], .list .str [str "a"]]])

/-- `print(a + b)`, at an integer type. -/
def sum (k : IntTy) (a b : Int) : Program := program [] <|
  say (.op (.showInt k) [.op (.arith .add k) [.int a, .int b]])

/-- `print(", ".join("a b c".split(" ")))`, and the length of `0..=4`. -/
def pieces : Program := program [] <|
  .seq (say (.op (.list .join) [str ", ", .op (.list .split) [str "a b c", str " "]])) <|
    print (.op (.list .len) [.op (.list (.range true)) [.int 0, .int 4]])

-- What each prints is what the Reference says; the objects made and left are the machine's.
example : ran greeting never 60 = some ("né, 3!\n", none, true, 5, 0) := by decide +kernel
example : ran greeting always 60 = some ("né, 3!\n", none, true, 5, 0) := by decide +kernel
example : ran kinds never 90 = some ("0\n1\n2\n", none, true, 6, 0) := by decide +kernel
example : ran compared never 90 =
    some ("(1, \"a\")true\nfalse\n", none, true, 12, 0) := by decide +kernel
example : ran pieces never 60 = some ("a, b, c\n5\n", none, true, 10, 0) := by decide +kernel

example : ran (sum .u8 200 55) never 60 = some ("255\n", none, true, 1, 0) := by decide +kernel
example : ran (sum .u8 200 56) never 60 = some ("", some (.panic .overflow), false, 0, 0) := by
  decide +kernel
-- A `u64` over the largest `i64`, whose word is a negative number.
example : ran (sum .u64 (2 ^ 63) 5) never 60 =
    some ("9223372036854775813\n", none, true, 1, 0) := by decide +kernel
example : ran (sum .i8 (-128) 1) never 60 = some ("-127\n", none, true, 1, 0) := by
  decide +kernel
-- 200 isn't an `i8`: `compile` refuses the program.
example : ran (sum .i8 200 1) never 60 = none := by decide +kernel

end Examples

end Translate

end Counts

end Stilt
