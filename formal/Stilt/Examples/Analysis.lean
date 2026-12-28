import Stilt.Analysis.Agree.Theorem

/-!
# What the analysis proves

Bodies whose marks the analysis proves whole, or doesn't (`Expr.verified`): a literal index of a
list literal, a division by a literal, one guarded by `d != 0`, a store at a range loop's
variable over `0..xs.len()`, a `while` whose counter starts at zero and only grows, the literal
arms of a `match`, a read `m[k]` after `m.contains(k)` or after a store of `k`, and a sum of small
known values on `i8`, and an index `h % xs.len()` or the middle of a search; not an unguarded
division, a store over `0..=xs.len()`, nor a sum that may overflow. A release build of each drops
the checks the analysis proves and runs as the reference interpreter does
(`Program.runRelease_eq`). The kernel is slow to follow a loop, so the bodies with one, and the
indexes, are evaluated (`#guard`).
-/

namespace Stilt.Examples.Analysis

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def proved (k : PanicKind) (e : Expr) : Expr := .form (.proved [k]) e
private def div (a b : Expr) : Expr := .op (.arith .div .i64) [a, b]
private def len (xs : Name) : Expr := .op (.list .len) [.var xs]

/-- `let xs = [1, 2, 3]; xs[2]`. -/
example : (Expr.letIn "xs" (.list (.int .i64)) (.list (.int .i64) [.int 1, .int 2, .int 3])
    (proved .bounds (.index (.var "xs") (.int 2)))).verified = true := by decide

example : (Expr.letIn "xs" (.list (.int .i64)) (.list (.int .i64) [.int 1, .int 2, .int 3])
    (proved .bounds (.index (.var "xs") (.int 3)))).verified = false := by decide

/-- `n / 2`, `n / d` and `if d != 0 { n / d } else { 0 }`. -/
example : (proved .divideByZero (div (.var "n") (.int 2))).verified = true := by decide

example : (proved .divideByZero (div (.var "n") (.var "d"))).verified = false := by decide

example : (Expr.if (.op (.compare .ne .i64) [.var "d", .int 0]) (.int .i64)
    (proved .divideByZero (div (.var "n") (.var "d"))) (.int 0)).verified = true := by decide

/-- `for i in 0..xs.len() { xs[i] = 0 }`, and not over `0..=xs.len()`. -/
private def storeAll (inclusive : Bool) : Expr :=
  .for "i" (.int .i64) (.op (.list (.range inclusive)) [.int 0, len "xs"])
    (proved .bounds (.assign ⟨"xs", [.index (.var "i")]⟩ (.int 0)))

example : (storeAll false).verified = true := by decide

example : (storeAll true).verified = false := by decide

-- `var i = 0; while i < xs.len() { xs[i] = 0; i = i + 1 }`: the loop's head keeps `i >= 0`.
#guard (Expr.varIn "i" (.int .i64) (.int 0)
    (.while (.op (.compare .lt .i64) [.var "i", len "xs"])
      (.seq (proved .bounds (.assign ⟨"xs", [.index (.var "i")]⟩ (.int 0)))
        (.assign ⟨"i", []⟩ (.op (.arith .add .i64) [.var "i", .int 1]))))).verified

/-- `let a = 3; a + 4` on `i8`, and not `a + b` of an unknown `b`. -/
example : (Expr.letIn "a" (.int .i8) (.int 3)
    (proved .overflow (.op (.arith .add .i8) [.var "a", .int 4]))).verified = true := by decide

example : (Expr.letIn "a" (.int .i8) (.int 3)
    (proved .overflow (.op (.arith .add .i8) [.var "a", .var "b"]))).verified = false := by decide

/-- `let xs = [1, 2, 3]; match i { 0 => xs[i], 1 | 2 => xs[i], _ => 0 }`: each literal arm knows
`i`, and not an arm whose pattern binds a name. -/
private def arms (third : Arm) : Expr :=
  .letIn "xs" (.list (.int .i64)) (.list (.int .i64) [.int 1, .int 2, .int 3])
    (.match (.var "i") (.int .i64)
      [⟨.int 0, [], none, proved .bounds (.index (.var "xs") (.var "i"))⟩,
       ⟨.or (.int 1) (.int 2), [], none, proved .bounds (.index (.var "xs") (.var "i"))⟩, third])

example : (arms ⟨.wild, [], none, .int 0⟩).verified = true := by decide

example : (arms ⟨.bind "j", ["j"], none, proved .bounds (.index (.var "xs") (.var "j"))⟩).verified =
    false := by decide

/-- `m[k]` of a map `m`, its check of `missing-key` marked. -/
private def mapRead (k : Name) : Expr := proved .missingKey (.op (.map .index) [.var "m", .var k])

private def contains : Expr := .op (.map .contains) [.var "m", .var "k"]

/-- `if m.contains(k) { m[k] } else { 0 }`, and not after `m = m.remove(k)`. -/
example : (Expr.if contains (.int .i64) (mapRead "k") (.int 0)).verified = true := by decide

example : (Expr.if contains (.int .i64)
    (.seq (.assign ⟨"m", []⟩ (.op (.map .remove) [.var "m", .var "k"])) (mapRead "k"))
    (.int 0)).verified = false := by decide

/-- `m = m.insert(k, 1); m[k]`. -/
example : (Expr.seq (.assign ⟨"m", []⟩ (.op (.map .insert) [.var "m", .var "k", .int 1]))
    (mapRead "k")).verified = true := by decide

/-- `if m.contains(k) { let t: i64 = k; m = m.insert(t, m[t] + 1) }`, as the export writes
`m[k] += 1`, and not when `t` isn't an integer. -/
private def bump (τ : Ty) : Expr :=
  .if contains (.int .i64)
    (.letIn "t" τ (.var "k") (.assign ⟨"m", []⟩ (.op (.map .insert)
      [.var "m", .var "t", .op (.arith .add .i64) [mapRead "t", .int 1]]))) .unit

example : (bump (.int .i64)).verified = true := by decide

example : (bump .bool).verified = false := by decide

/-- `var i = 0; while i < 10 { i = i + 1 }; 1 / (11 - i)`: widening finds the counter's upper
bound at the loop's head, so after the loop `i` is 10 and `11 - i` isn't zero, while `10 - i` is. -/
private def counted (top : Int) : Expr :=
  .varIn "i" (.int .i64) (.int 0)
    (.seq (.while (.op (.compare .lt .i64) [.var "i", .int 10])
        (.assign ⟨"i", []⟩ (.op (.arith .add .i64) [.var "i", .int 1])))
      (proved .divideByZero (div (.int 1) (.op (.arith .sub .i64) [.int top, .var "i"]))))

#guard (counted 11).verified

#guard !(counted 10).verified

/-! ## facts.relative-bounds

From the facts that the tests before an index give. -/

private def arith (o : Arith) (a b : Expr) : Expr := .op (.arith o .i64) [a, b]

/-- Whether the analysis proves the bounds check of `xs[i]` where the facts `ds` hold. -/
private def inRange (ds : List Diff) (i : Expr) : Bool :=
  (an false 0 (Facts.top.insertAll ds) (proved .bounds (.index (.var "xs") i))).ok

/-- `0 <= x`, and `x <= xs.len() - k`. -/
private def natural (x : Name) : Diff := ⟨.zero, .val x, 0⟩
private def within (x : Name) (k : Int) : Diff := ⟨.val x, .len "xs", -k⟩
private def nonempty : Diff := ⟨.zero, .len "xs", -1⟩

/-- `h % xs.len()`. -/
private def wrapped : Expr := arith .rem (.var "h") (len "xs")

-- In range when `h >= 0` and `xs` isn't empty, and not without either, nor is an index one more.
#guard inRange [natural "h", nonempty] wrapped
#guard !inRange [natural "h"] wrapped
#guard !inRange [nonempty] wrapped
#guard !inRange [natural "h", nonempty] (arith .add wrapped (.int 1))

/-- `0 <= lo`, `hi <= xs.len()`, and `lo < hi` or `lo <= hi`. -/
private def search (strict : Bool) : List Diff :=
  [natural "lo", within "hi" 0, ⟨.val "lo", .val "hi", if strict then -1 else 0⟩]

/-- `(lo + hi) / 2`. -/
private def half : Expr := div (arith .add (.var "lo") (.var "hi")) (.int 2)

/-- `from + (hi - lo) / c`. -/
private def middle (start : Name) (c : Int) : Expr :=
  arith .add (.var start) (div (arith .sub (.var "hi") (.var "lo")) (.int c))

-- In range when `lo < hi`, and not when `lo` may be `hi`, nor when `lo` may be negative.
#guard inRange (search true) half
#guard !inRange (search false) half
#guard !inRange (search true).tail half

-- In range for `c` 2 or 3, and not for 1, which gives `hi`, nor from another start.
#guard inRange (search true) (middle "lo" 2)
#guard inRange (search true) (middle "lo" 3)
#guard !inRange (search true) (middle "lo" 1)
#guard !inRange (search true) (middle "o" 2)

-- A mark on the division hides nothing.
#guard inRange (search true) (arith .add (.var "lo")
  (proved .divideByZero (div (arith .sub (.var "hi") (.var "lo")) (.int 2))))

/-- facts.intervals: with `0 <= n < 100`, whether `n / 10 - k`, or `n % 10 - k`, is proved non-zero. -/
private def digits (o : Arith) (k : Int) : Bool :=
  (an false 0 (Facts.top.insertAll [natural "n", ⟨.val "n", .zero, 99⟩])
    (proved .divideByZero (div (.int 1) (arith .sub (arith o (.var "n") (.int 10)) (.int k))))).ok

-- Both lie between 0 and 9.
#guard digits .div 10
#guard digits .rem 10
#guard !digits .div 9

end Stilt.Examples.Analysis
