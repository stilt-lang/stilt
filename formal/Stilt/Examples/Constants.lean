import Stilt.ValueParams.Constants

/-!
# Constants computed, on the Reference's examples

Constants whose values use the integer operators: what each computes to, and those that are E0355,
each at the operation that has no value (declarations.constant-arithmetic). Their values are those of
the Reference's chapter on numbers.
-/

namespace Stilt.Examples.Constants

/-- A program of constants alone. -/
def consts (cs : List ConstDecl) : Decls := ⟨[], [], [], [], [], [], [], cs⟩

abbrev u8 : Ty := .int .u8
abbrev i8 : Ty := .int .i8

/-- `a o b` at the type `k`. -/
abbrev ar (o : Arith) (k : IntTy) (a b : Expr) : Expr := .op (.arith o k) [a, b]
abbrev neg (k : IntTy) (a : Expr) : Expr := .op (.neg k) [a]

/-- What the last constant of `cs` is as a value argument. -/
def value (cs : List ConstDecl) : Option ValueArg := cs.getLast?.bind fun c => (consts cs).constArg? c.name

/-- The E0355 errors of the constants, each a constant and the part of its value that has none. -/
def errors (cs : List ConstDecl) : List (Name × Expr) := constsWithoutValue (consts cs) cs.reverse

/-! ## Values -/

/-- `const ROWS: i64 = 3`, `const COLS: i64 = 4`, and
`const LAST: i64 = (ROWS - 1) * COLS + COLS - 1`, which is `11`. -/
def grid : List ConstDecl :=
  [⟨"ROWS", .i64, .int 3⟩, ⟨"COLS", .i64, .int 4⟩, ⟨"LAST", .i64, ar .sub .i64
    (ar .add .i64 (ar .mul .i64 (ar .sub .i64 (.var "ROWS") (.int 1)) (.var "COLS")) (.var "COLS")) (.int 1)⟩]
example : value grid = some (.int .i64 11) := by decide +kernel
example : errors grid = [] := rfl

/-- `-7 / 2` is `-3` and `-7 % 2` is `-1` (numbers.division-and-remainder). -/
example : value [⟨"HALF", .i64, ar .div .i64 (.int (-7)) (.int 2)⟩] = some (.int .i64 (-3)) := by decide +kernel
example : value [⟨"REST", .i64, ar .rem .i64 (.int (-7)) (.int 2)⟩] = some (.int .i64 (-1)) := by decide +kernel

/-- `250 +% 10` at `u8` is `4` (numbers.wrapping). -/
example : value [⟨"AROUND", u8, .op (.wrapping .add .u8) [.int 250, .int 10]⟩] = some (.int .u8 4) := by
  decide +kernel

/-- `1 << (WIDTH + 1)` with `const WIDTH: u8 = 4` is `32`: the amount has a type of its own
(numbers.shifts). -/
example : value [⟨"WIDTH", u8, .int 4⟩,
    ⟨"WIDER", .i64, .op (.shift .left .i64 .u8) [.int 1, ar .add .u8 (.var "WIDTH") (.int 1)]⟩] =
      some (.int .i64 32) := by decide +kernel

/-- `!0b1111` at `u8` is `240` (numbers.bitwise-operators). -/
example : value [⟨"HIGH", u8, .op (.complement .u8) [.int 15]⟩] = some (.int .u8 240) := by decide +kernel

/-! ## Constants without a value -/

/-- `const SUM: u8 = 200 + 100` is E0355, whether or not the program uses it. -/
def sum : ConstDecl := ⟨"SUM", u8, ar .add .u8 (.int 200) (.int 100)⟩
example : errors [sum] = [("SUM", sum.value)] := rfl
example : ¬(consts [sum]).ConstsHaveValues := by decide +kernel

/-- And so are `1 / 0`, and `1 << 32` at `i32` (numbers.shift-amounts). -/
example : errors [⟨"QUOTIENT", .i64, ar .div .i64 (.int 1) (.int 0)⟩] =
    [("QUOTIENT", ar .div .i64 (.int 1) (.int 0))] := rfl
example : errors [⟨"TOO_FAR", .int .i32, .op (.shift .left .i32 .i64) [.int 1, .int 32]⟩] =
    [("TOO_FAR", .op (.shift .left .i32 .i64) [.int 1, .int 32])] := rfl

/-- `const LOWEST: i8 = -128`, and `const NEGATED: i8 = -LOWEST`. -/
def negated : List ConstDecl := [⟨"LOWEST", i8, .int (-128)⟩, ⟨"NEGATED", i8, neg .i8 (.var "LOWEST")⟩]

/-- A unary `-` in no operand is no error: `NEGATED` panics where the program first uses it, and so
does `const OF_NOTHING: i8 = -NEGATED` (declarations.constant-evaluation). -/
example : errors (negated ++ [⟨"OF_NOTHING", i8, neg .i8 (.var "NEGATED")⟩]) = [] := rfl
example : (consts negated).constRun "NEGATED" = .error (.panic .overflow) := rfl

/-- In an operand it is one, at the `-`: `0 + -LOWEST`. -/
example : errors (negated ++ [⟨"IN_OPERAND", i8, ar .add .i8 (.int 0) (neg .i8 (.var "LOWEST"))⟩]) =
    [("IN_OPERAND", neg .i8 (.var "LOWEST"))] := rfl

/-- And the name of a constant whose first use panics is one, at the name: `NEGATED + 1`. -/
example : errors (negated ++ [⟨"OF_NEGATED", i8, ar .add .i8 (.var "NEGATED") (.int 1)⟩]) =
    [("OF_NEGATED", .var "NEGATED")] := rfl

/-- Only the first operation that panics is an error: in `[1 + 1, 2 * (3 / 0), 4 / 0]`, the
`3 / 0`. -/
example : errors [⟨"SEVERAL", .list .i64, .list .i64 [ar .add .i64 (.int 1) (.int 1),
    ar .mul .i64 (.int 2) (ar .div .i64 (.int 3) (.int 0)), ar .div .i64 (.int 4) (.int 0)]⟩] =
      [("SEVERAL", ar .div .i64 (.int 3) (.int 0))] := rfl

/-- A constant with an error gives no second one where another names it: `SUM + 1`. -/
example : errors [sum, ⟨"OF_ERROR", u8, ar .add .u8 (.var "SUM") (.int 1)⟩] = [("SUM", sum.value)] := rfl

/-! ## What isn't a constant expression -/

/-- `1.5 + 2.5`, `1 < 2` and `!true` are E0326: the integer operators are on integers alone
(declarations.constant-expressions). -/
example : ¬(Expr.op (.farith .add .f64) [.op (.float .f64 15 true 1) [], .op (.float .f64 25 true 1) []]).IsConstant := by
  intro h; cases h; contradiction
example : ¬(Expr.op (.compare .lt .i64) [.int 1, .int 2]).IsConstant := by intro h; cases h; contradiction
example : ¬(Expr.op .not [.bool true]).IsConstant := by intro h; cases h; contradiction

end Stilt.Examples.Constants
