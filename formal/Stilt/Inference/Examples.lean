import Stilt.Inference.Answers

/-!
# Inference on the Reference's examples

Each example runs `answer` on a body that a paragraph on inference speaks of, or on one that shows
the rule rejecting. The numbers are the positions that a term gives its expressions.
-/

namespace Stilt.Inference.Examples

/-- An empty row. -/
def noRow : Row := ⟨false, none, [], [], none⟩

def param (P : Name) : TypeParam := { name := P, bounds := [] }

/-- `Option<T>`, `type Cache<K, V> = | Cache(Map<K, V>)`, the function `Map.new<K, V>() -> Map<K, V>`,
the function `same<T>(x: T, y: T) -> T`, and the record type `R = { x: i64, y: str }`. -/
def items : Sigs where
  fn f :=
    if f = "Map.new" then some ⟨[param "K", param "V"], [], .fn [] (.map (.param "K") (.param "V")) noRow⟩
    else if f = "same" then
      some ⟨[param "T"], [], .fn [(.let, .param "T"), (.let, .param "T")] (.param "T") noRow⟩
    else none
  record R := if R = "R" then some ⟨"R", [("x", .i64), ("y", .str)], [], []⟩ else none
  variant T :=
    if T = optionName then some ⟨optionName, [("None", []), ("Some", [.param "T"])], ["T"], []⟩
    else if T = "Cache" then
      some ⟨"Cache", [("Cache", [.map (.param "K") (.param "V")])], ["K", "V"], []⟩
    else none

/-- The answer for a body in a function with the parameters `Γ`. -/
def of (Γ : List (Name × Ty)) (t : Term) : Answer :=
  answer items ⟨[], fun _ _ => False, fun _ _ => False, []⟩ (Γ.map fun p => (p.1, ⟨p.2, false⟩))
    (.body noRow .unit) none t

/-- Whether the answer is a type, and `τ`. -/
def typed (τ : Ty) : Answer → Bool
  | .typed σ => decide (σ = τ)
  | _ => false

/-- Whether the answer is undecided types, introduced at the positions `ps`. -/
def undecided (ps : List Nat) : Answer → Bool
  | .undecided qs => decide (qs = ps)
  | _ => false

/-- Whether the answer is an error for a reason that `P` accepts. -/
def fails (P : Reason → Bool) : Answer → Bool
  | .error r => P r
  | _ => false

def row (es : List Term) : Terms := es.foldr .cons .nil

abbrev int (n : Int) : Term := .lit 0 (.int n)
/-- `2.0` -/
abbrev two : Term := .lit 0 (.float 2 false 0)
abbrev text : Term := .const (.str "s")
abbrev call (f : Term) (es : List Term) : Term := .call noRow f (row es)
/-- `let x = e`, and the rest of the block. -/
abbrev let' (x : Name) (e rest : Term) : Term := .bind false x none e rest
/-- `var x = e`, and the rest of the block. -/
abbrev var' (x : Name) (e rest : Term) : Term := .bind true x none e rest
/-- `|x| body`, at `p`, with its body after it. -/
abbrev fn (p : Nat) (x : Name) (body : Term) : Term := .closure p (p + 1) [(x, none)] noRow body
/-- `Map.new()` at `p`. -/
abbrev newMap (p : Nat) : Term := call (.use p "Map.new") []
abbrev some' (p : Nat) (e : Term) : Term := .variant p optionName "Some" (row [e])
/-- The end of a block without a final expression, whose type is `()`. -/
abbrev done : Term := .const .unit

/-! ## Literals -/

/-- `5` alone is an `i64`, and `2.0` an `f64` (numbers.literal-defaults). -/
example : typed .i64 (of [] (int 5)) = true := by decide +kernel
example : typed (.float .f64) (of [] two) = true := by decide +kernel

/-- In `var total = 0` followed by `total + price` with `price: f64`, the literal `0` is an `f64`
(numbers.literal-defaults and numbers.integer-literals). -/
example : typed (.float .f64) (of [("price", .float .f64)] (var' "total" (int 0)
    (let' "sum" (.binary (.arith .add) (.var "total") (.var "price")) (.var "total")))) = true := by
  decide +kernel

/-- A float literal takes no integer type: `n + 2.0` with `n: i64` is an error at `2.0`
(numbers.float-literals and expressions.right-operand). -/
example : fails (fun | .mismatch (.lit _ (.float ..)) .i64 _ => true | _ => false)
    (of [("n", .i64)] (.binary (.arith .add) (.var "n") two)) = true := by decide +kernel

/-! ## Expected types -/

/-- An element is checked against the type that the first established, so `[1, "s"]` is an error at
`"s"`, and `["s", 1]` at `1` (types.expected-types and types.mismatch). -/
example : fails (fun | .mismatch (.const (.str _)) _ .str => true | _ => false)
    (of [] (.list 1 (row [int 1, text]))) = true := by decide +kernel
example : fails (fun | .mismatch (.lit _ (.int _)) .str _ => true | _ => false)
    (of [] (.list 1 (row [text, int 1]))) = true := by decide +kernel

/-- `let x: u8 = n` with `n: i64` is an error at `n`, checked against the annotation, whose type a
literal takes (types.expected-types and types.mismatch). -/
example : fails (fun | .mismatch (.var "n") (.int .u8) .i64 => true | _ => false)
    (of [("n", .i64)] (.bind false "x" (some (.int .u8)) (.var "n") done)) = true := by decide +kernel
example : typed (.int .u8) (of [] (.bind false "x" (some (.int .u8)) (int 7) (.var "x"))) = true := by
  decide +kernel

/-- The branch after the first whose type isn't `Never` is checked against that one's type, and a
branch of type `Never` agrees with any (types.expected-types, expressions.if and
declarations.never). -/
example : fails (fun | .mismatch (.lit _ (.int _)) .str _ => true | _ => false)
    (of [("c", .bool)] (.ite (.var "c") text (int 1))) = true := by decide +kernel
example : typed .i64 (of [("c", .bool)] (.ite (.var "c") .stop (int 1))) = true := by decide +kernel
example : typed .i64 (of [("c", .bool)] (.ite (.var "c") (int 1) .stop)) = true := by decide +kernel

/-- An argument is checked against its parameter's type, which an earlier argument may have
decided: `same(1, "s")` is an error at `"s"` (types.expected-types). -/
example : fails (fun | .mismatch (.const (.str _)) _ .str => true | _ => false)
    (of [] (call (.use 1 "same") [int 1, text])) = true := by decide +kernel

/-- No type contains itself: in `|f| f(f)` the argument would have a type that holds itself, and
is a mismatch (types.infinite-types). -/
example : fails (fun | .mismatch (.var "f") _ _ => true | _ => false)
    (of [] (fn 1 "f" (call (.var "f") [.var "f"]))) = true := by decide +kernel

/-! ## Types that must be known -/

/-- After `var xs = []`, the call `xs.push(1)` is valid and decides the element type
(types.known-types). -/
example : typed (.list .i64)
    (of [] (var' "xs" (.list 1 .nil) (.seq (.push "xs" (int 1)) (.var "xs")))) = true := by decide +kernel

/-- Whether the answer is E0312 at a use of `x`. -/
def unknownX : Answer → Bool := fails fun | .unknown (.var "x") => true | _ => false

/-- The receiver of a method, the base of a field access, an indexed value and the iterable of a
`for` must have known types. A closure's parameter without an annotation has none, so each is
E0312, unless what precedes it decides the type, as `[x, ns]` with `ns: List<i64>` does
(types.known-types). -/
example : unknownX (of [] (fn 1 "x" (.len (.var "x")))) = true := by decide +kernel
example : unknownX (of [] (fn 1 "x" (.field (.var "x") "y"))) = true := by decide +kernel
example : unknownX (of [] (fn 1 "x" (.index (.var "x") (int 0)))) = true := by decide +kernel
example : unknownX (of [] (fn 1 "x" (.forIn "y" (.var "x") done))) = true := by decide +kernel
example : typed (.fn [(.let, .list .i64)] .i64 noRow) (of [("ns", .list .i64)]
    (fn 1 "x" (let' "l" (.list 2 (row [.var "x", .var "ns"])) (.len (.var "x"))))) = true := by decide +kernel

/-- A field of a record whose type is known has its declared type, and one that the record doesn't
have is an error at the access (types.field-access). -/
example : typed .str (of [("r", .record "R" [])] (.field (.var "r") "y")) = true := by decide +kernel
example : fails (fun | .wrong (.field _ "z") => true | _ => false)
    (of [("r", .record "R" [])] (.field (.var "r") "z")) = true := by decide +kernel

/-! ## Bounds of ranges -/

/-- `let b: u8 = i` -/
def byte : Term := .bind false "b" (some (.int .u8)) (.var "i") done

/-- `for i in 0..10 { let b: u8 = i }` is valid: an open literal bound takes its type from how the
loop variable is used. With `n: i64`, `for i in 0..n { let b: u8 = i }` is an error at the `i`
(types.range-bounds). -/
example : typed .unit (of [] (.range "i" false (int 0) (int 10) byte)) = true := by decide +kernel
example : fails (fun | .mismatch (.var "i") (.int .u8) _ => true | _ => false)
    (of [("n", .i64)] (.range "i" false (int 0) (.var "n") byte)) = true := by decide +kernel

/-! ## Undecided types -/

/-- `let xs = []` is E0312 at `[]` when nothing else constrains `xs` (types.undecided-types), and
so it is after `xs.len()`, which decides nothing (types.undecided-type-location). -/
example : undecided [9] (of [] (let' "xs" (.list 9 .nil) done)) = true := by decide +kernel
example : undecided [9] (of [] (let' "xs" (.list 9 .nil) (let' "n" (.len (.var "xs")) done))) = true := by
  decide +kernel

/-- The error is reported only when the body has no other error (types.undecided-types): here `"s" + 1`,
an operator that `str` doesn't have (expressions.left-operand-first). -/
example : fails (fun | .wrong (.binary ..) => true | _ => false)
    (of [] (let' "xs" (.list 9 .nil) (.binary (.arith .add) text (int 1)))) = true := by decide +kernel

/-- `Some(Map.new())` is an error at `Map.new()`, because the type parameter of `Some` is decided
as a `Map` (types.undecided-type-location). -/
example : undecided [7] (of [] (let' "m" (some' 3 (newMap 7)) done)) = true := by decide +kernel

/-- `Cache(Map.new())` is an error at `Cache`, which introduces the types that those of `Map.new()`
become (types.undecided-type-location). -/
example : undecided [3] (of [] (let' "c" (.variant 3 "Cache" "Cache" (row [newMap 7])) done)) = true := by
  decide +kernel

/-- `([], Map.new())` is two errors, at `[]` and at `Map.new()`, because the tuple introduces
neither, and `Map.new()`, which introduces two types, is one error
(types.undecided-type-location). -/
example : undecided [3, 7] (of [] (let' "p" (.tuple (row [.list 3 .nil, newMap 7])) done)) = true := by
  decide +kernel

/-- A closure's parameter that nothing decides is an error at the closure
(types.undecided-type-location). -/
example : undecided [4] (of [] (let' "f" (fn 4 "x" done) done)) = true := by decide +kernel

/-- The body of a closure, when it has type `Never`, leaves the closure's result type undecided, and
is where the error is: `let f = |x: i64| unreachable()`. A use that decides the type leaves no error
(types.undecided-type-location). -/
def neverEnds : Term := .closure 4 5 [("x", some .i64)] noRow .stop
example : undecided [5] (of [] (let' "f" neverEnds done)) = true := by decide +kernel

/-- Such a closure whose parameter has no annotation is two errors, at the closure and at its body. -/
example : undecided [4, 5] (of [] (let' "f" (fn 4 "x" .stop) done)) = true := by decide +kernel
example : typed .bool (of [] (let' "f" neverEnds (.ite (call (.var "f") [int 1]) (.const (.bool true)) (.const (.bool false))))) =
    true := by decide +kernel

/-! ## Closures -/

/-- `let id = |x| x`, then `id(1)`, then `id(e)`. -/
def idTwice (e : Term) : Term :=
  let' "id" (fn 1 "x" (.var "x")) (let' "a" (call (.var "id") [int 1]) (call (.var "id") [e]))

/-- A `let` that binds a closure gives it one type: after `let id = |x| x`, the calls `id(1)` and
`id("s")` are a type mismatch at `"s"`, and `id(1)` and `id(2)` are valid
(types.closures-not-generalized). -/
example : fails (fun | .mismatch (.const (.str _)) _ .str => true | _ => false)
    (of [] (idTwice text)) = true := by decide +kernel
example : typed .i64 (of [] (idTwice (int 2))) = true := by decide +kernel

/-- No types give the first a type, in whatever order they are looked for: the name of a closure
has one type in its whole block (types.closures-not-generalized). -/
theorem idTwice_untyped (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : Effects) (τ : Ty) :
    ¬ Types D scope Γ fx (idTwice text) τ := by
  intro h
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨-, -, -, h⟩ := h
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨-, -, h₁, h₂⟩ := h
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨hf, hes, -⟩ := h₁
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨hf', hes', -⟩ := h₂
  obtain ⟨hx⟩ := hf
  obtain ⟨hx'⟩ := hf'
  obtain _ | ⟨he, hn⟩ := hes
  obtain _ | ⟨he', hn'⟩ := hes'
  cases hn; cases hn'; cases he'
  obtain _ | ⟨hk, -⟩ := he
  simp only [Ctx.lookup, Ctx.bind, List.lookup_cons] at hx hx'
  simp at hx hx'
  rw [hx.1] at hx'
  simp at hx'
  rw [hx'.1.1] at hk
  cases hk

/-- A generic function is instantiated afresh at each use, where a closure isn't:
`same(1, 1)`, then `same("s", "s")` (types.no-type-arguments). -/
example : typed .str (of [] (let' "a" (call (.use 1 "same") [int 1, int 1])
    (call (.use 2 "same") [text, text]))) = true := by decide +kernel

end Stilt.Inference.Examples
