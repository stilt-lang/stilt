import Stilt.Counts.Machine
import Stilt.Semantics

/-!
# The types that a translation reads

A value of the machine has lost its type: `()`, `false` and 0 are one number. So `compile` gives
each variable a register and a type, and checks the type of each expression that it translates. It
reads a record's field and a variant's payload at the places that the declarations give them.
-/

namespace Stilt

namespace Counts

namespace Translate

/-- Where a variable is, and its type. -/
structure Slot where
  reg : Nat
  type : Ty

/-- The variables in scope, the newest first. -/
abbrev Slots := List (Name × Slot)

/-- `x`, when the condition holds. -/
def ensure {α : Type} (c : Prop) [Decidable c] (x : Option α) : Option α := if c then x else none

theorem ensure_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {a : α} :
    ensure c x = some a ↔ c ∧ x = some a := by
  unfold ensure; split <;> simp_all

/-- The most parts that a value has: a position under it is an `i64`. -/
def most : Nat := 2 ^ 62

/-- The name that a record's value has, and its fields with their types. A tuple is a record whose
fields are its positions. -/
def fieldsOf (D : Decls) : Ty → Option (Name × List (Name × Ty))
  | .tuple τs => some (tupleName, positions τs)
  | .record R args => (D.record? R).map fun d => (R, d.fieldsAt args)
  | _ => none

/-- The position of a field, with its type. -/
def fieldAt (D : Decls) (σ : Ty) (f : Name) : Option (Nat × Ty) := do
  let (_, fs) ← fieldsOf D σ
  let k ← fs.findIdx? (·.1 == f)
  let g ← fs[k]?
  ensure (k < most) (some (k, g.2))

/-- The position of a variant among those of its type, which is the first word of its values, with
the types of its payload. -/
def ctorAt (D : Decls) (σ : Ty) (C : Name) : Option (Nat × List Ty) :=
  match σ with
  | .variant T args => do
    let d ← D.variant? T
    let k ← (d.ctorsAt args).findIdx? (·.1 == C)
    let c ← (d.ctorsAt args)[k]?
    ensure (k < most) (some (k, c.2))
  | _ => none

mutual

/-- The type of an expression, where the calculus doesn't write it and nothing expects one. It is
only a guess: `comp` checks the expression at the type that this gives. -/
def guess (D : Decls) : Expr → Slots → Ty
  | .var x, Γ | .move x, Γ => match Γ.lookup x with
    | some s => s.type
    | none => .unit
  | .int _, _ => .i64
  | .bool _, _ => .bool
  | .record R args _, _ => .record R args
  | .variant T args _ _, _ => .variant T args
  | .list τ _, _ => .list τ
  | .op .tuple es, Γ => .tuple (guesses D es Γ)
  | .op (.arith _ k) _, _ => .int k
  | .op (.compare _ _) _, _ | .op .not _, _ => .bool
  | .op (.showInt _) _, _ | .op .concat _, _ => .str
  | .op (.list .len) _, _ => .i64
  | .op (.list .push) (e :: _), Γ => guess D e Γ
  | .index e _, Γ => match guess D e Γ with
    | .list τ => τ
    | _ => .unit
  | .field e f, Γ => match fieldAt D (guess D e Γ) f with
    | some (_, τ) => τ
    | none => .unit
  | .letIn x τ _ b, Γ | .varIn x τ _ b, Γ => guess D b ((x, ⟨0, τ⟩) :: Γ)
  | .seq _ b, Γ => guess D b Γ
  | .if _ τ _ _, _ | .match _ τ _, _ | .call _ _ τ, _ => τ
  | .try e, Γ | .form _ e, Γ => guess D e Γ
  | _, _ => .unit

def guesses (D : Decls) : List Expr → Slots → List Ty
  | [], _ => []
  | e :: es, Γ => guess D e Γ :: guesses D es Γ

end

end Translate

end Counts

end Stilt
