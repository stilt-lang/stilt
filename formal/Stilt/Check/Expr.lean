import Stilt.Check.ExprRules
import Stilt.Check.ExprForms

/-!
# The checker of bodies

`infer` gives an expression of the calculus a type with its derivation in `HasType`, or the reason
why it finds none, and `exprChecker` checks it against the type that its place expects: with the
checker of declarations (`Stilt.Check.Decls`), it derives `Program.WellTyped` of a program.

What it gives is proved by its type. That it finds a type wherever there is one is not proved: it
types each expression from its parts, and guesses the types that an expression doesn't write, those
of an integer literal, an empty map and a `panic`, from the type that its place expects
(`operandHint`). A refusal is no proof that the expression has no type.
-/

namespace Stilt.Check

variable {D : Decls} {scope : RowScope}

/-- Types an expression with the rule of its form, whose parts `self` types. -/
def step (pairing : Pairing scope) (self : Infer D scope) : Infer D scope := fun Γ fx want e =>
  match e with
  | .var x => varType Γ fx x
  | .move _ => .error "a move, which only a run writes"
  | .int n => intType Γ fx want n
  | .bool _ => .ok ⟨.bool, .bool⟩
  | .unit => .ok ⟨.unit, .unit⟩
  | .record R args fields => recordType self Γ fx R args fields
  | .variant T args C payload => variantType self Γ fx T args C payload
  | .list τ es => listType self Γ fx τ es
  | .op o es => opType self Γ fx want o es
  | .view es => viewType self Γ fx want es
  | .field e f => fieldType self Γ fx e f
  | .index e i => indexType self Γ fx want e i
  | .fnRef f types rows => fnRefType pairing Γ fx f types rows
  | .method Tr m τ => methodType Γ fx Tr m τ
  | .closure ps result ρ body => closureType self Γ fx ps result ρ body
  | .call callee args result => callType pairing self Γ fx callee args result
  | .letIn x τ init body => letType self Γ fx want x τ init body
  | .varIn x τ init body => varInType self Γ fx want x τ init body
  | .assign p e => assignType self Γ fx p e
  | .seq a b => seqType self Γ fx want a b
  | .if c τ a b => ifType self Γ fx c τ a b
  | .match e τ arms => matchType self Γ fx e τ arms
  | .for x τ e body => forType self Γ fx x τ e body
  | .raise e => raiseType self Γ fx e
  | .try e => tryType self Γ fx want e
  | .tryCatch e E x h τ => tryCatchType self Γ fx e E x h τ
  | .while c body => whileType self Γ fx c body
  | .loop body => loopType self Γ fx body
  | .break => breakType Γ fx
  | .continue => continueType Γ fx
  | .return e => returnType self Γ fx e
  | .perform op e => performType pairing self Γ fx op e
  | .withH E control h b => withType pairing self Γ fx want E control h b
  | .held ns hs body => heldType self Γ fx want ns hs body
  | .form k m => formType self Γ fx want k m

/-- Types an expression whose parts nest at most `fuel` deep. -/
def infer (pairing : Pairing scope) : (fuel : Nat) → Infer D scope
  | 0 => fun _ _ _ _ => .error "an expression that nests too deep"
  | n + 1 => step pairing (infer pairing n)

/-- The deepest nesting of an expression that the checker follows. -/
def depth : Nat := 100000

/-- The checker of bodies in the declarations `D`. -/
def exprChecker (D : Decls) : BodyChecker D where
  expr _ pairing Γ fx e τ := fitting (infer pairing depth) Γ fx e τ

end Stilt.Check
