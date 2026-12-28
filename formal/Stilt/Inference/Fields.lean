import Stilt.Inference.Terms

/-!
# Fields read through an `Option`

A field access on a record or a tuple gives the field's type. On an `Option<T>` it reads the field
of the value inside, and the type of the read depends on the field's type
(types.fields-through-option and types.option-field-types). `reads` finds both, and the expression
of the calculus that the access stands for.
-/

namespace Stilt.Inference

/-- The type of the field `f` of a record or, as `e.0`, of a tuple (types.field-access). -/
def Sigs.fieldOf (G : Sigs) (f : Name) : Ty → Option Ty
  | .record R args => ((G.record R).filter (args.length = ·.typeParams.length)).bind
      fun r => (r.fieldsAt args).lookup f
  | .tuple τs => (positions τs).lookup f
  | _ => none

/-- Whether the program has the prelude's `type Option<T> = | None | Some(T)`. -/
def Sigs.hasOption (G : Sigs) : Bool :=
  match G.variant optionName with
  | some t => match t.typeParams with
    | [p] => decide (t.ctors = [("None", []), ("Some", [.param p])])
    | _ => false
  | none => false

/-- The `U` of an `Option<U>`. -/
def Ty.option? : Ty → Option Ty
  | .variant V [U] => if V = optionName then some U else none
  | _ => none

/-- What a field access gives. -/
inductive Read where
  /-- The field itself, of the type `τ`. -/
  | direct (τ : Ty)
  /-- A read through an `Option`, of the type `Option<U>`: the `match` that it means, on the
  expression it is given. -/
  | through (U : Ty) (m : TySubst → Expr → Expr)

def Read.type : Read → Ty
  | .direct τ => τ
  | .through U _ => U.option

/-- The access as the calculus has it, on the expression `b`. -/
def Read.expr (f : Name) : Read → TySubst → Expr → Expr
  | .direct _, _, b => .field b f
  | .through _ m, ρ, b => .form .optionField (m ρ b)

/-- The `U` of the `Option<U>` that a read through an `Option` gives, and the value of its `Some`
arm, where `x` is the value inside: `x.f` itself when it is an `Option`, so that the read adds no
level of `Option`, and `Some(x.f)` otherwise (types.option-field-types). -/
def Read.inner (f x : Name) (τ : Ty) : Ty × (TySubst → Expr) :=
  match Ty.option? τ with
  | some U => (U, fun _ => .field (.var x) f)
  | none => (τ, fun ρ => .variant optionName [τ.substTys ρ] "Some" [.field (.var x) f])

variable (G : Sigs) (scope : RowScope) (strict : Bool)

/-- The read of the field `f` of the value inside an `Option`, from the access on that value. The
type of the field must be known at the access `t`, by its outermost constructor
(types.option-field-known). -/
def Read.lift (t : Term) (f : Name) (r : Read) : M Read := do
  let (U, i) ← match r with
    | .through U m => pure (U, fun ρ => Expr.form .optionField (m ρ (.var "x")))
    | .direct τ => do pure (Read.inner f "x" (← known strict t τ))
  later fun _ ρ => (U.substTys ρ).WellFormed scope
  pure (.through U fun ρ b => b.throughOption (U.substTys ρ) "x" (i ρ))

/-- The access `e.f` on a value of the type `σ`, through each `Option` that `σ` is
(types.fields-through-option). The type of `e` must be known (types.known-types), and so must the
type inside each `Option`. -/
def reads (e : Term) (f : Name) : Ty → M Read
  | .variant V [σ] =>
    if V = optionName ∧ G.hasOption = true then do
      let r ← reads e f σ
      r.lift scope strict (.field e f) f
    else fail (.wrong (.field e f))
  | σ => do
    let σ' ← known strict e σ
    match G.fieldOf f σ' with
    | some τ => pure (.direct τ)
    | none => fail (.wrong (.field e f))

end Stilt.Inference
