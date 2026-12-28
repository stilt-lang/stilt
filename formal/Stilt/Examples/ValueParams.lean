import Stilt.ValueParams.Theorem

/-!
# Value parameters

The integers modulo a constant, `type Mod<p: u64> = { value: u64 }`, with a function generic over
the modulus: what the checks of value parameters accept, each mistake that they reject, and runs in
both models of memory at two moduli. Each program raises the value it shows, as in
`Stilt.Examples`.
-/

namespace Stilt.Examples.ValueParams

private def u64 : Ty := .int .u64

/-- `p: u64`. -/
private def modulus : TypeParam := { name := "p", bounds := [], value := some u64 }

/-- `type Mod<p: u64> = { value: u64 }`, whose field doesn't name `p`. -/
private def mod : RecordDecl := ⟨"Mod", [("value", u64)], ["p"], [("p", u64)]⟩

/-- `Mod<a>`. -/
private def modOf (a : Ty) : Ty := .record "Mod" [a]

/-- The value argument `n` of the type `u64`. -/
private def lit (n : Int) : Ty := .value (.int .u64 n)

/-- `p`, read as a value in the body. -/
private def readP : Expr := .op (.valueOf (.param "p") u64) []

/-- `fn add<p: u64>(a: Mod<p>, b: Mod<p>) -> Mod<p> { Mod { value: (a.value + b.value) % p } }`. -/
private def add : FnDecl :=
  ⟨"add", [modulus], [], [⟨.let, "a", modOf (.param "p"), none⟩, ⟨.let, "b", modOf (.param "p"), none⟩],
    modOf (.param "p"), Row.pure,
    .record "Mod" [.param "p"] [("value", .op (.arith .rem .u64)
      [.op (.arith .add .u64) [.field (.var "a") "value", .field (.var "b") "value"], readP])], {}⟩

private def decls : Decls := ⟨[mod], [], [add], [], [], [], [], []⟩

/-- `Mod { value: n }` at `Mod<m>`. -/
private def at_ (m n : Int) : Expr := .record "Mod" [lit m] [("value", .int n)]

/-- `add(Mod { value: a }, Mod { value: b }).value` at `Mod<m>`, whose modulus inference finds. -/
private def sum (m a b : Int) : Expr :=
  .field (.call (.fnRef "add" [lit m] []) [.value (at_ m a), .value (at_ m b)] (modOf (lit m))) "value"

/-- A program whose `main` raises a `u64`. -/
private def program (D : Decls) (main : Expr) : Program :=
  ⟨D, .raise main, ⟨false, some u64, [], [], none⟩, {}, {}⟩

/-! ## Runs -/

/-- Both models give the same observation. -/
private def agree (p : Program) (o : Observation) : Prop :=
  (p.runCopy 64).observe = o ∧ (p.runInPlace 64).observe = o

/-- `5 + 4` is `2` modulo `7`: `p` reads as `7` in the instance. -/
example : agree (program decls (sum 7 5 4)) (.raised (.int 2)) := ⟨rfl, rfl⟩

/-- And `9` modulo `10`. -/
example : agree (program decls (sum 10 5 4)) (.raised (.int 9)) := ⟨rfl, rfl⟩

/-! ## What the checks accept -/

example : (program decls (sum 7 5 4)).ValueParams := by decide

/-- `fn both<p: u64, q: u64>(a: Mod<p>, b: Mod<q>) -> Mod<q>`: `Mod<p>` and `Mod<q>` are two types,
though a call may give both one value (generics.equal-types). -/
example : modOf (.param "p") ≠ modOf (.param "q") ∧
    (modOf (.param "p")).substTys [("p", lit 7), ("q", lit 7)] =
      (modOf (.param "q")).substTys [("p", lit 7), ("q", lit 7)] := by decide

/-- `p` in the body of `add` is a `u64`. -/
example (fx : Effects) : HasType decls add.scope [] fx readP u64 :=
  .op (.valueOf rfl) .nil (Op.keysIn_of_nil rfl)
    ⟨fun _ h => (nomatch h), fun _ h => by cases h; decide⟩ (Op.noIo rfl)

/-! ## What they reject -/

/-- The program with one more function of one parameter `x`, whose body is `()`. -/
private def withFn (ps : List TypeParam) (τ : Ty) (x : Name := "x") (body : Expr := .unit) : Program :=
  program { decls with functions := [add, ⟨"f", ps, [], [⟨.let, x, τ, none⟩], .unit, Row.pure, body, {}⟩] }
    (sum 7 5 4)

/-- `fn f(x: Mod<3>)` is accepted. -/
example : (withFn [] (modOf (lit 3))).ValueParams := by decide

/-- `fn f(x: Mod<-1>)`: a literal out of the range of `u64`, E0320. -/
example : ¬(withFn [] (modOf (lit (-1)))).ValueParams := by decide

/-- `fn f(x: Mod<true>)`: a literal of another type, E0311. -/
example : ¬(withFn [] (modOf (.value (.bool true)))).ValueParams := by decide

/-- `fn f<n: i64>(x: Mod<n>)`: a value parameter of another type, E0311. -/
example : ¬(withFn [{ name := "n", bounds := [], value := some .i64 }] (modOf (.param "n"))).ValueParams := by
  decide

/-- `fn f(x: Mod<i64>)`: a type for a value parameter, E0347. -/
example : ¬(withFn [] (modOf .i64)).ValueParams := by decide

/-- `fn f<T>(x: Mod<T>)`: a type parameter for a value parameter, E0347. -/
example : ¬(withFn [{ name := "T", bounds := [] }] (modOf (.param "T"))).ValueParams := by decide

/-- `fn f(x: List<3>)`: a literal for a type parameter, E0347. -/
example : ¬(withFn [] (.list (lit 3))).ValueParams := by decide

/-- `fn f<n: u64>(x: List<n>)`: a value parameter for a type parameter, E0347. -/
example : ¬(withFn [{ name := "n", bounds := [], value := some u64 }] (.list (.param "n"))).ValueParams := by
  decide

/-- `fn f(x: Mod<7, 7>)`: two arguments for one parameter, E0300. -/
example : ¬(withFn [] (.record "Mod" [lit 7, lit 7])).ValueParams := by decide

/-- `fn f<n: u64>(x: i64)`: nothing determines `n`, E0346. -/
example : ¬(withFn [{ name := "n", bounds := [], value := some u64 }] .i64).ValueParams := by decide

/-- `fn f<n: str>(x: str)`: a value parameter of a type that is neither an integer type nor `bool`,
E0345. -/
example : ¬(withFn [{ name := "n", bounds := [], value := some .str }] .str).ValueParams := by decide

/-- `fn f<p: u64, p: u64>(x: Mod<p>)`: one name twice, E0208. -/
example : ¬(withFn [modulus, modulus] (modOf (.param "p"))).ValueParams := by decide

/-- `fn f<p: u64>(p: Mod<p>)`: a parameter named as a value parameter in scope, E0348. -/
example : ¬(withFn [modulus] (modOf (.param "p")) "p").ValueParams := by decide

/-- `fn f<p: u64>(x: Mod<p>) { let p = 3; }`, E0348. -/
example : ¬(withFn [modulus] (modOf (.param "p")) "x" (.letIn "p" .i64 (.int 3) .unit)).ValueParams := by
  decide

/-! ## Constants as arguments -/

/-- `const PRIME: u64 = 7`, `const LOW: i64 = -9_223_372_036_854_775_808`,
`const SAME: i64 = LOW` and `const HIGH: i64 = -LOW`. -/
private def consts : Decls :=
  { decls with consts := [⟨"PRIME", u64, .int 7⟩, ⟨"LOW", .i64, .int (-9223372036854775808)⟩,
      ⟨"SAME", .i64, .var "LOW"⟩, ⟨"HIGH", .i64, .op (.neg .i64) [.var "LOW"]⟩] }

/-- So `Mod<PRIME>` is `Mod<7>`. -/
example : (consts.constArg? "PRIME").map .value = some (lit 7) := by
  simp [consts, Decls.constArg?, constArgIn, Expr.argOf, lit, u64]

/-- A constant that names another is its value. -/
example : consts.constArg? "SAME" = some (.int .i64 (-9223372036854775808)) := by
  simp [consts, Decls.constArg?, constArgIn, Expr.argOf]

/-- The computation of `HIGH` overflows, so it is no argument: E0347 (generics.constant-arguments). -/
example : consts.constArg? "HIGH" = none := by
  simp [consts, Decls.constArg?, constArgIn, Expr.argOf]
  decide

end Stilt.Examples.ValueParams
