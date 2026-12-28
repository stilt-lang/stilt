import Stilt.WellTyped

/-!
# What the checker of bodies gives the checker of declarations

`Program.WellTyped` is a derivation, and two checkers build it from a program: `Stilt.Check.Expr`
types the bodies, and the checker of declarations everything around them. This file is what the
second reads of the first: the type of a check, which gives a proof or the reason why there is
none, and `BodyChecker`, the checks of an expression against an expected type and of a function's
body against its signature.

The checks are of the judgment that checks every row (`HasType`), not of the lenient one. A
well-typed program is one whose every row checks and whose non-escaping parameters don't escape
(`Program.TypedIn.wellTyped` and `Program.WellTyped.typedIn`), so a checker of bodies needs neither
the non-escaping names nor the implicit row variables, and refuses no program for want of them.
-/

namespace Stilt.Check

/-- Why a check refuses: the rule that fails, and where. -/
abbrev Reason := String

/-- A check of `P`: a proof of `P`, or the reason why the check finds none. A reason is no proof
that `P` is false. It is a notation, not a definition, so that `do` finds the monad `Except Reason`
under it. -/
scoped notation:max "Checked " P:max => Except Reason (PLift P)

/-- A check that a decision settles. -/
def Checked.of (P : Prop) [Decidable P] (why : Unit → Reason) : Checked P :=
  if h : P then .ok ⟨h⟩ else .error (why ())

/-- What a check that succeeded proves. -/
theorem Checked.holds {P : Prop} {c : Checked P} (h : c.toBool = true) : P := by
  cases c with
  | ok p => exact p.down
  | error _ => cases h

/-- The pairs of a scope as computations: `RowScope` holds them as propositions. A `true` is a
proof, and a `false` promises nothing. -/
structure Pairing (scope : RowScope) where
  pairs : Name → Ty → Bool
  passOn : Name → Ty → Bool
  pairs_sound : ∀ {v E}, pairs v E = true → scope.pairs v E
  passOn_sound : ∀ {v E}, passOn v E = true → scope.passOn v E

/-- The scope of `main` and of constants pairs nothing. -/
def Pairing.closed : Pairing .closed := ⟨fun _ _ => false, fun _ _ => false, nofun, nofun⟩

/-- The pairs of a function's signature (effects.paired-row-variables). -/
def _root_.Stilt.FnDecl.pairing (d : FnDecl) : Pairing d.scope :=
  let paired := fun v E =>
    (paramRows (d.params.map Param.sig) ++ [d.row]).any fun ρ => ρ.vars.contains v && ρ.raise == some E
  have sound : ∀ {v E}, paired v E = true → d.pairs v E := by
    intro v E h
    obtain ⟨ρ, hρ, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    exact ⟨ρ, hρ, h⟩
  ⟨paired, paired, sound, sound⟩

/-- An expression that fits an expected type where `fx` holds: what `Program.TypedIn` asks of
`main`, and `Decls.ConstsTyped` of a constant's value. -/
def Fitting (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : Effects) (e : Expr) (τ : Ty) : Prop :=
  ∃ σ, HasType D scope Γ fx e σ ∧ Fits σ τ

/-- A checker of bodies in the declarations `D`, which `Stilt.Check.Expr` gives. -/
structure BodyChecker (D : Decls) where
  /-- Checks an expression against the type that its place expects. -/
  expr (scope : RowScope) (pairing : Pairing scope) (Γ : Ctx) (fx : Effects) (e : Expr) (τ : Ty) :
    Checked (Fitting D scope Γ fx e τ)

namespace BodyChecker

variable {D : Decls} (check : BodyChecker D)

/-- Checks a function's body against its signature, as `Program.TypedIn` asks of each function. -/
def fn (d : FnDecl) : Checked (d.WellTyped D d.scope) :=
  check.expr d.scope d.pairing (Ctx.params [] d.params) (Effects.body d.row d.result) d.body d.result

/-- Checks `main`'s body against `()` and the program's row, as `Program.TypedIn` asks. -/
def main (e : Expr) (ρ : Row) : Checked (Fitting D .closed [] (Effects.body ρ .unit) e .unit) :=
  check.expr .closed .closed [] (Effects.body ρ .unit) e .unit

/-- Checks a constant's value against its type, with the constants before it in scope, as
`Decls.ConstsTyped` asks. -/
def const (before : List ConstDecl) (c : ConstDecl) :
    Checked (Fitting D .closed (constCtx before) (Effects.body Row.pure .never) c.value c.type) :=
  check.expr .closed .closed (constCtx before) (Effects.body Row.pure .never) c.value c.type

end BodyChecker

end Stilt.Check
