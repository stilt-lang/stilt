import Stilt.Inference.Examples

/-!
# Inference of value arguments on examples

A value parameter is a type parameter of the calculus that takes a value (`TypeParam.value`), and a
use of what declares it gives it an unknown as it does each type parameter
(generics.value-parameter-inference). So what is proved of the types that inference finds
(`body_hasType` and `body_principal`) holds of the values too: with those it finds, a body is typed,
each being a value of its parameter's type (`TypeArgsFit`), and it finds them wherever some values
give the body a type.
-/

namespace Stilt.Inference.ValueExamples

open Examples (noRow row int call fn typed undecided fails)

/-- `n: i64`, a value parameter. -/
def size : TypeParam := { name := "n", bounds := [], value := some .i64 }
def modulus : TypeParam := { name := "p", bounds := [], value := some (.int .u64) }

/-- `Mod<p>` and `Array<T, n>`. -/
abbrev mod (p : Ty) : Ty := .record "Mod" [p]
abbrev array (τ n : Ty) : Ty := .record "Array" [τ, n]
abbrev value (n : Int) : Ty := .value (.int .u64 n)

/-- `type Mod<p: u64> = { value: u64 }`, `add<p: u64>(a: Mod<p>, b: Mod<p>) -> Mod<p>`,
`fill<T, n: i64>(x: T) -> Array<T, n>` and `apply<n: i64>(g: fn(Array<i64, n>))`. -/
def items : Sigs where
  fn f :=
    if f = "add" then
      some ⟨[modulus], [], .fn [(.let, mod (.param "p")), (.let, mod (.param "p"))] (mod (.param "p")) noRow⟩
    else if f = "fill" then
      some ⟨[Examples.param "T", size], [], .fn [(.let, .param "T")] (array (.param "T") (.param "n")) noRow⟩
    else if f = "apply" then
      some ⟨[size], [], .fn [(.let, .fn [(.let, array .i64 (.param "n"))] .unit noRow)] .unit noRow⟩
    else none
  record R := if R = "Mod" then some ⟨"Mod", [("value", .int .u64)], ["p"], [("p", .int .u64)]⟩ else none
  variant _ := none

def of (Γ : List (Name × Ty)) (h : Option Ty) (t : Term) : Answer :=
  answer items ⟨[], fun _ _ => False, fun _ _ => False, []⟩ (Γ.map fun p => (p.1, ⟨p.2, false⟩))
    (.body noRow .unit) h t

/-- A call takes its values from its arguments' types: `add(a, a)` with `a: Mod<7>` is a `Mod<7>`, and
`add(a, b)` with `b: Mod<11>` is an error at `b`. -/
example : typed (mod (value 7)) (of [("a", mod (value 7))] none (call (.use 1 "add") [.var "a", .var "a"])) = true := by
  decide +kernel
example : fails (fun | .mismatch (.var "b") _ _ => true | _ => false)
    (of [("a", mod (value 7)), ("b", mod (value 11))] none (call (.use 1 "add") [.var "a", .var "b"])) = true := by
  decide +kernel

/-- From the type that the call is expected to have, as `let z: Array<i64, 4> = fill(0)`, and a value
that nothing determines is E0312 at the use, as in `let z = fill(0)`. -/
example : typed (array .i64 (.value (.int .i64 4)))
    (of [] (some (array .i64 (.value (.int .i64 4)))) (call (.use 1 "fill") [int 0])) = true := by decide +kernel
example : undecided [1] (of [] none (call (.use 1 "fill") [int 0])) = true := by decide +kernel

/-- A closure whose type gives no size determines none, as in `apply(|a| {})`. -/
example : undecided [1] (of [] none (call (.use 1 "apply") [fn 2 "a" (.const .unit)])) = true := by decide +kernel

/-- A record literal takes them from the expected type, as `let a: Mod<7> = Mod { value: 3 }`, and
without one, `Mod { value: 3 }` is E0312. -/
example : typed (mod (value 7)) (of [] (some (mod (value 7))) (.record 1 "Mod" ["value"] (row [int 3]))) = true := by
  decide +kernel
example : undecided [1] (of [] none (.record 1 "Mod" ["value"] (row [int 3]))) = true := by decide +kernel

/-- A generic function named as a value takes them from the expected function type, as
`let f: fn(Mod<7>, Mod<7>) -> Mod<7> = add`. -/
example : typed (.fn [(.let, mod (value 7)), (.let, mod (value 7))] (mod (value 7)) noRow)
    (of [] (some (.fn [(.let, mod (value 7)), (.let, mod (value 7))] (mod (value 7)) noRow)) (.use 1 "add")) = true := by
  decide +kernel

end Stilt.Inference.ValueExamples
