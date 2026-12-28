import Stilt.Coverage.Arms

/-!
# An `if let` that always matches

`always` decides whether an `if let` gets the warning W0303 (expressions.if-let-always): its pattern
alone covers the type matched, and holds no constant. `always_iff` proves the decision right both
ways, so an `if let` without the warning has a value whose `else` runs, unless a constant is why.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- The one arm of an `if let`. -/
def onlyArm (p : Pattern) : Arm := { pattern := p, binders := p.binders, guard := none, body := .unit }

/-- Whether an `if let` gets the warning W0303. -/
def always (D : Decls) (τ : Ty) (p : Pattern) : Bool :=
  match uncovered D τ [onlyArm p] with
  | .no => !p.hasConst
  | _ => false

/-- **An `if let` whose pattern holds no constant gets the warning exactly when its pattern matches
every value of the type** (expressions.if-let-always), so when its `else` never runs. -/
theorem always_iff (hD : D.WellFormed) {τ : Ty} {p : Pattern} {σs : List Ty} (h : PatFits D p τ σs)
    (hc : p.hasConst = false) {s : TySubst} (hs : Shown D τ s [p]) (η : REnv) :
    always D τ p = true ↔ ∀ v, typedAt D s η v τ → Hits p v := by
  have hfit : ArmsFit D τ [onlyArm p] := fun a ha => ⟨σs, List.mem_singleton.1 ha ▸ h⟩
  have := uncovered_iff hD hfit (s := s) (by simpa [onlyArm] using hs) η
  simp only [List.mem_singleton, exists_eq_left, Arm.counts, onlyArm, hc, Option.isNone_none, Bool.not_false,
    Bool.and_self, true_and] at this
  rw [← this, always]
  show _ ↔ uncovered D τ [onlyArm p] = .no
  cases uncovered D τ [onlyArm p] <;> simp [hc]

/-- A pattern that holds a constant never gets it (patterns.guards-and-constants). -/
theorem always_const {τ : Ty} {p : Pattern} (hc : p.hasConst = true) : always D τ p = false := by
  unfold always
  split <;> simp [hc]

/-- The prelude's `Option<T>`. -/
private def option : VariantDecl :=
  { name := "Option", ctors := [("None", []), ("Some", [.param "T"])], typeParams := ["T"] }

/-- `if let x = e` gets the warning, and `if let Some(x) = e` doesn't, for an `Option<bool>`. -/
example : let D : Decls := ⟨[], [option], [], [], [], [], [], []⟩
    always D (.variant "Option" [.bool]) (.bind "x") = true ∧
    always D (.variant "Option" [.bool]) (.variant "Option" "Some" [.bind "x"]) = false ∧
    always D (.variant "Option" [.never]) (.variant "Option" "None" []) = true := ⟨rfl, rfl, rfl⟩

end Stilt.Coverage
