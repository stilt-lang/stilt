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

end Stilt.Check.Examples
