import Stilt.Check.Expr
import Stilt.Semantics

/-!
# Operations that raise

Runs, in both models of memory, of a `with` whose operation has an error in its row
(handlers.with and handlers.raise-after-resume). A raise that leaves the body of a handler that
resumes is the performance's, where a `catch` around the performance takes it. So is one that
leaves a body that takes control before it resumes, and the rest of the block goes on. Once the
body has resumed, a raise that leaves it ends the program, and no `catch` takes it, but one in the
body. With each run, the type that the checker of bodies finds for the `with`, and the uses that it
refuses.
-/

namespace Stilt.Examples.OperationRows

open Check

private def parse : Operation := ⟨"Parse", "parse"⟩
private def log : Operation := ⟨"Log", "log"⟩

/-- The row of `raise<str>`, and of a body that takes control in a handler of the type `i64`, whose
operation gives `i64` and raises a `str`. -/
private def raises : Row := { Row.pure with raise := some .str }
private def controls : Row := { raises with resume := some (.i64, .i64) }
private def io : Row := { Row.pure with io := true }

/-- The type of the body of an operation that takes an `i64` and gives one. -/
private def body (ρ : Row) : Ty := .fn [(.let, .i64)] .i64 ρ

/-- `effect Parse { fn parse(n: i64) -> i64 / raise<str> }` and
`effect Log { fn log(n: i64) -> i64 / io }`, with the records of their handlers' bodies: `Other` raises
an error of another type than its operation, and `Loud` raises where its operation doesn't. -/
def decls : Decls where
  records := [⟨"Strict", [("parse", body raises)], [], []⟩, ⟨"Taking", [("parse", body controls)], [], []⟩,
    ⟨"Other", [("parse", body { Row.pure with raise := some .i64 })], [], []⟩,
    ⟨"Logger", [("log", body io)], [], []⟩, ⟨"Loud", [("log", body raises)], [], []⟩]
  variants := []
  functions := []
  impls := []
  traits := []
  traitImpls := []
  effects := [⟨"Parse", [("parse", .i64, .i64, raises)]⟩, ⟨"Log", [("log", .i64, .i64, io)]⟩]

private def str (s : String) : Expr := .op (.str s) []
private def add (a b : Expr) : Expr := .op (.arith .add .i64) [a, b]

/-- A handler: the record of its one closure, whose parameter is `n`. -/
private def handler (R op : Name) (ρ : Row) (e : Expr) : Expr :=
  .record R [] [(op, .closure [⟨.let, "n", .i64, none⟩] .i64 ρ e)]

/-- `try e catch _ => 7`. -/
private def orSeven (e : Expr) : Expr := .tryCatch e .str "e" (.int 7) .i64

/-- `Parse.parse(1)`, and `1 + (try Parse.parse(1) catch _ => 7)`. -/
private def performs : Expr := .perform parse (.int 1)
private def caught : Expr := add (.int 1) (orSeven performs)

/-- A handler that resumes, whose body raises. -/
private def strict : Expr := .withH "Parse" false (handler "Strict" "parse" raises (.raise (str "no"))) caught

/-- A `with` of a handler that takes control with the body `e`. -/
private def taking (e : Expr) : Expr := .withH "Parse" true (handler "Taking" "parse" controls e) caught

/-- `raise "no"`, before any `resume`. -/
private def early : Expr := taking (.raise (str "no"))

/-- `let r = resume(10); raise "late"`. -/
private def late : Expr :=
  taking (.letIn "r" .i64 (.perform .resume (.int 10)) (.raise (str "late")))

/-- `let r = resume(10); try raise "late" catch _ => r + 100`. -/
private def kept : Expr :=
  taking (.letIn "r" .i64 (.perform .resume (.int 10))
    (.tryCatch (.raise (str "late")) .str "e" (add (.var "r") (.int 100)) .i64))

/-- A program whose `main` raises the list of `e`'s value. -/
private def program (e : Expr) : Program :=
  ⟨decls, .raise (.list .i64 [e]), ⟨false, some (.list .i64), [], [], none⟩, {}, {}⟩

/-- Whether both models show the raise of the list of `k`. -/
private def gives (e : Expr) (k : Int) : Bool :=
  let shows : Observation → Bool := fun
    | .raised (.list [.int k']) => k == k'
    | _ => false
  shows ((program e).runCopy 64).observe && shows ((program e).runInPlace 64).observe

/-- Whether both models end by a raise after a `resume`. -/
private def endsLate (e : Expr) : Bool :=
  let ends : Observation → Bool := fun
    | .ended .raisedAfterResume => true
    | _ => false
  ends ((program e).runCopy 64).observe && ends ((program e).runInPlace 64).observe

/-! ## Runs -/

/-- The `catch` around the performance takes what the body raises, and the block goes on. -/
example : gives strict 8 = true := by decide +kernel
example : gives early 8 = true := by decide +kernel

/-- A raise after the `resume` ends the program, whatever `catch` stands around the `with`. -/
example : endsLate late = true := by decide +kernel
example : endsLate (orSeven late) = true := by decide +kernel

/-- One that the body takes leaves the body to give the `with`'s value. -/
example : gives kept 111 = true := by decide +kernel

/-! ## Types -/

/-- The type that the checker finds for an expression in the row `ρ`. -/
private def typeOf (e : Expr) (ρ : Row := Row.pure) : Option Ty :=
  ((infer (D := decls) .closed 100 [] (Effects.body ρ .unit) none e).toOption).map (·.1)

/-- The raises of these bodies aren't the `with`'s, whose row is pure. -/
example : typeOf strict = some .i64 ∧ typeOf early = some .i64 ∧ typeOf late = some .i64 ∧
    typeOf kept = some .i64 := by decide +kernel

private def under (e : Expr) : Expr := .withH "Parse" false (handler "Strict" "parse" raises (.int 1)) e

/-- A performance that may raise needs a `try`, and a row that holds the error (effects.marking and
effects.missing-effects). -/
example : typeOf (under performs) raises = none := by decide +kernel
example : typeOf (under (.try performs)) raises = some .i64 := by decide +kernel
example : typeOf (under (.try performs)) = none := by decide +kernel

/-- A body raises no error of another type than its operation's, and none where its operation
raises none, whatever the row around the `with` holds (handlers.handler-literals). -/
example : typeOf (.withH "Parse" false (handler "Other" "parse" { Row.pure with raise := some .i64 }
    (.raise (.int 1))) caught) { Row.pure with raise := some .i64 } = none := by decide +kernel
example : typeOf (.withH "Log" false (handler "Loud" "log" raises (.raise (str "no"))) (.int 1)) raises =
    none := by decide +kernel

private def logged (e : Expr) : Expr := .withH "Log" false
  (handler "Logger" "log" io (.seq (.op (.world (.write false true)) [str "line"]) (.var "n"))) e

/-- The `io` of an operation is its performance's too: the `with` doesn't add it, and code that performs
the operation has it. -/
example : typeOf (logged (.int 1)) = some .i64 := by decide +kernel
example : typeOf (logged (.perform log (.int 1))) = none := by decide +kernel
example : typeOf (logged (.perform log (.int 1))) io = some .i64 := by decide +kernel

end Stilt.Examples.OperationRows
