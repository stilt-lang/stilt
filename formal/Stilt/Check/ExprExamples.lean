import Stilt.Check.Expr

/-!
# Examples of the checker of bodies

Expressions that the checker of bodies types, each with the derivation that it gives, and ones that
break a rule, which it refuses.
-/

namespace Stilt.Check.Examples

/-- An `Option`, a record and a recursive tree, a function that raises, and an effect. -/
def decls : Decls where
  records := [⟨"Point", [("x", .i64), ("y", .bool)], [], []⟩]
  variants := [⟨optionName, [("None", []), ("Some", [.param "T"])], ["T"], []⟩,
    ⟨"Tree", [("Leaf", []), ("Node", [.variant "Tree" [], .i64, .variant "Tree" []])], [], []⟩]
  functions := [⟨"risky", [], [], [⟨.let, "n", .i64, none⟩], .i64, { Row.pure with raise := some .str },
    .raise (.op (.str "no") []), {}⟩]
  impls := []
  traits := []
  traitImpls := []
  effects := []

/-- The type that the checker finds for an expression with no variable in scope, in a pure row. -/
def typeOf (e : Expr) (Γ : Ctx := []) (want : Option Ty := none) (ρ : Row := Row.pure) : Option Ty :=
  ((infer (D := decls) .closed 100 Γ (Effects.body ρ .unit) want e).toOption).map (·.1)

/-- What the checker finds is a type of the expression. -/
theorem typed_of_typeOf {e : Expr} {Γ : Ctx} {want : Option Ty} {ρ : Row} {τ : Ty}
    (h : typeOf e Γ want ρ = some τ) : HasType decls .closed Γ (Effects.body ρ .unit) e τ := by
  unfold typeOf at h
  cases hi : infer (D := decls) (scope := .closed) .closed 100 Γ (Effects.body ρ .unit) want e with
  | error _ => rw [hi] at h; cases h
  | ok t => rw [hi] at h; cases h; exact t.2

/-! ## Literals and operations -/

/-- An integer literal takes the type that its place expects, `i64` where none is
(numbers.integer-literals). -/
example : typeOf (.int 3) = some .i64 := by decide +kernel
example : typeOf (.int 3) (want := some (.int .u8)) = some (.int .u8) := by decide +kernel
/-- A type that doesn't hold the literal is refused. -/
example : typeOf (.int 300) (want := some (.int .u8)) = none := by decide +kernel

example : typeOf (.op (.arith .add .i64) [.int 1, .int 2]) = some .i64 := by decide +kernel
/-- An operand of another type. -/
example : typeOf (.op (.arith .add .i64) [.int 1, .bool true]) = none := by decide +kernel

/-! ## Bindings, places and statements -/

/-- `var x = 1; x = 2`, and the same of a `let`, which can't be modified
(modes.what-can-be-modified). -/
example : typeOf (.varIn "x" .i64 (.int 1) (.assign ⟨"x", []⟩ (.int 2))) = some .unit := by decide +kernel
example : typeOf (.letIn "x" .i64 (.int 1) (.assign ⟨"x", []⟩ (.int 2))) = none := by decide +kernel

/-- A statement that isn't the last of its block has type `()` (expressions.unused-values). -/
example : typeOf (.seq .unit (.int 1)) = some .i64 := by decide +kernel
example : typeOf (.seq (.int 1) .unit) = none := by decide +kernel

/-! ## Matches -/

/-- `match t { Leaf => 0, Node(_, n, _) => n }`: a tree's type holds itself, and only the columns that
an arm looks at are split. -/
example : typeOf (.match (.variant "Tree" [] "Leaf" []) .i64
    [⟨.variant "Tree" "Leaf" [], [], none, .int 0⟩,
      ⟨.variant "Tree" "Node" [.wild, .bind "n", .wild], ["n"], none, .var "n"⟩]) = some .i64 := by
  decide +kernel
/-- Without its first arm, the `match` doesn't cover a leaf (patterns.non-exhaustive-matches). -/
example : typeOf (.match (.variant "Tree" [] "Leaf" []) .i64
    [⟨.variant "Tree" "Node" [.wild, .bind "n", .wild], ["n"], none, .var "n"⟩]) = none := by
  decide +kernel

/-! ## Effects -/

/-- A call that can raise needs a `try` (effects.marking) and a row that holds the `raise`
(effects.missing-effects). -/
def call : Expr := .call (.fnRef "risky" [] []) [.value (.int 1)] .i64

example : typeOf (.try call) (ρ := { Row.pure with raise := some .str }) = some .i64 := by decide +kernel
example : typeOf call (ρ := { Row.pure with raise := some .str }) = none := by decide +kernel
example : typeOf (.try call) = none := by decide +kernel

/-- A `loop` that no `break` exits has type `Never`, and any other `()` (expressions.loop-types). -/
example : typeOf (.loop .unit) = some .never := by decide +kernel
example : typeOf (.loop .break) = some .unit := by decide +kernel
example : typeOf .break = none := by decide +kernel

/-! ## Forms -/

/-- `e else 0` on an `Option` (expressions.option-fallback), and on a value that is none. -/
def orElse (e : Expr) : Expr := .orElse optionName .i64 "v" e (.int 0)

example : typeOf (orElse (.variant optionName [.i64] "None" [])) = some .i64 := by decide +kernel
example : typeOf (orElse (.int 1)) = none := by decide +kernel

/-- `3` at `f64` is the float literal of its value (numbers.integer-literals); a form whose meaning
hasn't its shape is refused. -/
example : typeOf (.form .intFloat (.op (.float .f64 3 false 0) [])) = some (.float .f64) := by
  decide +kernel
example : typeOf (.form .intFloat (.int 3)) = none := by decide +kernel
example : typeOf (.form .optionField (.int 3)) = none := by decide +kernel

/-! ## Panics -/

/-- `panic("no")`, which has every type, and a `panic` without its message or with a value too many
(program.prelude-functions). -/
example : typeOf (.op (.panic .explicit) [.op (.str "no") []]) (want := some .bool) = some .bool := by
  decide +kernel
example (τ : Ty) : ¬ Op.Sig (.panic .explicit) [] τ := fun h => nomatch h
example (τ : Ty) : ¬ Op.Sig (.panic .explicit) [.str, .unit] τ := fun h => nomatch h
example (τ : Ty) : ¬ Op.Sig (.panic .unwrap) [] τ := fun h => nomatch h
/-- A hole has no operand (declarations.typed-holes). -/
example (τ : Ty) : ¬ Op.Sig (.panic .hole) [.unit] τ := fun h => nomatch h
/-- `array.fill("a")` at a negative size runs `"a"` and panics with `bounds`: its operand has the type
of the array's elements (generics.arrays). -/
example : typeOf (.op (.panic .bounds) [.op (.str "a") []]) (want := some (.list .str)) =
    some (.list .str) := by decide +kernel
example (τ : Ty) : ¬ Op.Sig (.panic .bounds) [] τ := fun h => nomatch h

/-! ## Compound assignments -/

/-- An operation on `x` and `4`, written back to `x`. -/
def writeBack (o : Op) : Expr :=
  .letIn "v" .i64 (.int 4) (.assign ⟨"x", []⟩ (.op o [.var "x", .var "v"]))

/-- `x += 4` is a compound assignment, and `x.push(4)`, which writes its result back as `+=` does,
isn't: `push` is no operator of an assignment (syntax.blocks). -/
example : (writeBack (.arith .add .i64)).Compound := .path (ts := []) (P := ⟨"x", []⟩) nofun rfl
example : ¬ (writeBack (.list .push)).Compound := by
  generalize hm : writeBack (.list .push) = m
  intro h
  cases h with
  | @path ts v σ e o P _ ho =>
    rcases ts with _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _⟩⟩ <;> cases hm
    cases ho
  | @entry ts v k σ e o P _ _ ho => rcases ts with _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _⟩⟩ <;> cases hm

/-- What an assignment through a map's element stores is what it writes there, or a copy of the part
around it. -/
theorem stored {ts : List Name} {T : Expr → Expr} {r : Expr} (h : Expr.ThroughEntry ts T r) (w : Expr) :
    ∃ P k x, T w = .assign P (.op (.map .insert) [P.read, .var k, x]) ∧
      (x = w ∨ ∃ n τ i b, x = .varIn n τ i b) := by
  induction h generalizing w with
  | @entry P k _ _ => exact ⟨P, k, w, rfl, .inl rfl⟩
  | step _ _ ih =>
    obtain ⟨P, k, x, hT, hx⟩ := ih (.varIn _ _ _ (.seq (.assign ⟨_, [_]⟩ w) (.var _)))
    exact ⟨P, k, x, hT, .inr (hx.elim (fun hx => ⟨_, _, _, _, hx⟩) id)⟩

/-- An operation on the element of the map `m` at the key `"a"` and `4`, stored back there. -/
def storeBack (o : Op) : Expr :=
  .letIn "k" .str (.op (.str "a") []) (.letIn "v" .i64 (.int 4) (.assign ⟨"m", []⟩
    (.op (.map .insert) [.var "m", .var "k", .op o [.op (.map .index) [.var "m", .var "k"], .var "v"]])))

/-- `m["a"] += 4` is an assignment through the map's element, and `m["a"].push(4)` written as one
isn't. -/
example : (storeBack (.arith .add .i64)).ThroughElement :=
  .compound (ts := [("k", .str, .op (.str "a") [])]) (.entry (P := ⟨"m", []⟩) nofun (.head _)) rfl
example : ¬ (storeBack (.list .push)).ThroughElement := by
  generalize hm : storeBack (.list .push) = m
  intro h
  cases h with
  | @assign ts T r v σ e hT =>
    obtain ⟨P, k, x, hx, hw⟩ := stored hT (.var v)
    rw [hx] at hm
    rcases ts with _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩ <;> cases hm
    rcases hw with h | ⟨_, _, _, _, h⟩ <;> cases h
  | @compound ts T r v σ e o hT ho =>
    obtain ⟨P, k, x, hx, hw⟩ := stored hT (.op o [r, .var v])
    rw [hx] at hm
    rcases ts with _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩ <;> cases hm
    rcases hw with h | ⟨_, _, _, _, h⟩ <;> cases h
    cases ho

/-- The checker refuses both. -/
example : typeOf (.form .compound (writeBack (.list .push))) [("x", ⟨.list .i64, true⟩)] = none := by
  decide +kernel
example : typeOf (.form .element (storeBack (.list .push))) [("m", ⟨.map .str (.list .i64), true⟩)] =
    none := by decide +kernel

end Stilt.Check.Examples
