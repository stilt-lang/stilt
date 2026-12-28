import Stilt.Check.ExprOps
import Stilt.Check.ExprPatterns
import Stilt.Check.ExprTasks

/-!
# The parts of expressions

The checker of bodies types an expression from the types of its parts. This file types the lists of
parts: operands, fields, arguments, the projections of a place and the arms of a `match`. Each
function takes the checker of the expressions inside (`Infer`), which `Stilt.Check.Expr` ties to
itself. A checker is given a guess of the type wanted, which only an expression that doesn't write
its own type reads, such as an integer literal: whoever asks compares the type found.
-/

namespace Stilt.Check

/-- A type of an expression, with its derivation. -/
abbrev Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : Effects) (e : Expr) :=
  { τ : Ty // HasType D scope Γ fx e τ }

/-- A checker of expressions: from the type wanted, if it is known, the type found. -/
abbrev Infer (D : Decls) (scope : RowScope) :=
  (Γ : Ctx) → (fx : Effects) → (want : Option Ty) → (e : Expr) → Except Reason (Typed D scope Γ fx e)

variable {D : Decls} {scope : RowScope} (self : Infer D scope) (Γ : Ctx) (fx : Effects)

/-- That a type fits the one expected. -/
def fits? (σ τ : Ty) : Checked (Fits σ τ) :=
  Checked.of (Fits σ τ) fun _ => s!"`{tyText σ}` where `{tyText τ}` is expected"

/-- That a type names only what is in scope. -/
def wellFormed? (scope : RowScope) (τ : Ty) : Checked (τ.WellFormed scope) :=
  Checked.of (τ.WellFormed scope) fun _ => s!"`{tyText τ}` names what isn't in scope, or views what can't be"

/-- Checks an expression against the type that its place expects. -/
def fitting (e : Expr) (τ : Ty) : Checked (Fitting D scope Γ fx e τ) := do
  let ⟨σ, h⟩ ← self Γ fx (some τ) e
  let ⟨hf⟩ ← fits? σ τ
  return ⟨σ, h, hf⟩

/-! ## Lists of expressions -/

/-- The types of the operands of `o`, whose value `want` is expected of, after those of the types
`prev`. -/
def operands (o : Op) (want : Option Ty) : (prev : List Ty) → (es : List Expr) →
    Except Reason { σs : List Ty // ExprsFit D scope Γ fx es σs }
  | _, [] => .ok ⟨[], .nil⟩
  | prev, e :: es => do
    let ⟨σ, h⟩ ← self Γ fx (operandHint o want prev) e
    let ⟨σs, hs⟩ ← operands o want (prev ++ [σ]) es
    return ⟨σ :: σs, .cons h (.refl _) hs⟩

/-- Checks expressions against types, position by position. -/
def exprsFit : (es : List Expr) → (τs : List Ty) → Checked (ExprsFit D scope Γ fx es τs)
  | [], [] => .ok ⟨.nil⟩
  | e :: es, τ :: τs => do
    let ⟨h⟩ ← fitting self Γ fx e τ
    let ⟨hs⟩ ← exprsFit es τs
    return ⟨let ⟨_, h, hf⟩ := h; .cons h hf hs⟩
  | _, _ => .error "another number of values than of types"

/-- Checks the fields of a record literal against the types declared for them. -/
def fieldsFit (declared : List (Name × Ty)) :
    (fields : List (Name × Expr)) → Checked (FieldsFit D scope Γ fx fields declared)
  | [] => .ok ⟨.nil⟩
  | (f, e) :: fields =>
    match hf : declared.lookup f with
    | none => .error s!"the record has no field `{f}`"
    | some τ => do
      let ⟨h⟩ ← (fitting self Γ fx e τ).mapError fun why => s!"field `{f}`: {why}"
      let ⟨hs⟩ ← fieldsFit declared fields
      return ⟨let ⟨_, h, hfit⟩ := h; .cons hf h hfit hs⟩

/-! ## Places -/

/-- The type that the projections of a place reach from a value of type `σ`. -/
def pathFits : (σ : Ty) → (path : List Projection) →
    Except Reason { τ : Ty // PathFits D scope Γ fx σ path τ }
  | σ, [] => .ok ⟨σ, .nil⟩
  | .record R args, .field f :: path =>
    match hr : D.record? R with
    | none => .error s!"`{R}` is no record"
    | some r =>
      match hf : (r.fieldsAt args).lookup f with
      | none => .error s!"`{R}` has no field `{f}`"
      | some τ =>
        if ha : args.length = r.typeParams.length then do
          let ⟨τ', h⟩ ← pathFits τ path
          return ⟨τ', .field hr ha hf h⟩
        else .error s!"`{R}` at another number of type arguments"
  | .tuple τs, .field f :: path =>
    match hf : (positions τs).lookup f with
    | none => .error s!"`{tyText (.tuple τs)}` has no element `{f}`"
    | some τ => do
      let ⟨τ', h⟩ ← pathFits τ path
      return ⟨τ', .elem hf h⟩
  | .param P, .field f :: path =>
    match hp : scope.types.find? (·.name == P) with
    | none => .error s!"`{P}` is no type parameter in scope"
    | some p =>
      match hf : p.fields.lookup f with
      | none => .error s!"no bound of `{P}` names the field `{f}`"
      | some τ => do
        let ⟨τ', h⟩ ← pathFits τ path
        have hn : p.name = P := by simpa using List.find?_some hp
        return ⟨τ', hn ▸ .boundField (List.mem_of_find?_eq_some hp) hf h⟩
  | .list τ, .index i :: path => do
    let ⟨hi⟩ ← fitting self Γ fx i .i64
    let ⟨τ', h⟩ ← pathFits τ path
    return ⟨τ', let ⟨_, hi, hf⟩ := hi; .index hi hf h⟩
  | σ, _ => .error s!"`{tyText σ}` has no such part to write"

/-- The type of a place that can be modified. -/
def placeFits : (p : Place) → Except Reason { τ : Ty // PlaceFits D scope Γ fx p τ }
  | ⟨x, path⟩ =>
    match hx : Γ.lookup x with
    | some ⟨σ, true⟩ => do
      let ⟨τ, h⟩ ← pathFits self Γ fx σ path
      return ⟨τ, .mk hx h⟩
    | some ⟨_, false⟩ => .error s!"`{x}` can't be modified"
    | none => .error s!"`{x}` isn't in scope"

/-! ## Arguments -/

/-- Checks the arguments of a call against the callee's parameters. -/
def argsFit : (args : List Arg) → (ps : List (Mode × Ty)) → Checked (ArgsFit D scope Γ fx args ps)
  | [], [] => .ok ⟨.nil⟩
  | .value e :: args, (m, τ) :: ps =>
    if hm : m ≠ .inout then do
      let ⟨h⟩ ← fitting self Γ fx e τ
      let ⟨hs⟩ ← argsFit args ps
      return ⟨let ⟨_, h, hf⟩ := h; .value hm h hf hs⟩
    else .error "a value where an `inout` argument is expected"
  | .inout p :: args, (.inout, τ) :: ps => do
    let ⟨σ, h⟩ ← placeFits self Γ fx p
    let ⟨hs⟩ ← argsFit args ps
    if hσ : σ = τ then return ⟨.inout (hσ ▸ h) hs⟩
    else throw s!"an `inout` place of type `{tyText σ}` where `{tyText τ}` is expected"
  | .inout _ :: _, _ :: _ => .error "an `inout` argument where a value is expected"
  | _, _ => .error "another number of arguments than of parameters"

/-! ## Arms -/

/-- Checks the guard of an arm, if it has one. -/
def guardFits : (g : Option Expr) → Checked (GuardFits D scope Γ fx g)
  | none => .ok ⟨.none⟩
  | some g => do
    let ⟨h⟩ ← fitting self Γ fx g .bool
    return ⟨let ⟨_, h, hf⟩ := h; .some h hf⟩

/-- Checks the arms of a `match` on values of type `σ`, whose bodies give values of type `τ`. -/
def armsFit (σ τ : Ty) : (arms : List Arm) → Checked (ArmsFit D scope Γ fx arms σ τ)
  | [] => .ok ⟨.nil⟩
  | arm :: arms => do
    let ⟨σs, hp⟩ ← fitPattern D arm.pattern σ
    if hb : arm.binders = arm.pattern.binders ∧ arm.binders.Nodup then
      let ⟨hg⟩ ← guardFits self (Γ.bindAll arm.binders σs) fx arm.guard
      let ⟨h⟩ ← fitting self (Γ.bindAll arm.binders σs) fx arm.body τ
      let ⟨hs⟩ ← armsFit σ τ arms
      return ⟨let ⟨_, h, hf⟩ := h; .cons hp hb.1 hb.2 hg h hf hs⟩
    else throw "an arm that binds other names than its pattern, or one twice"

end Stilt.Check
