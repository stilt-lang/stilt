import Stilt.Check.DeclsBasics

/-!
# Decisions on types and rows

What the typing rules ask of types and rows, decided: that a row fits within another
(effects.missing-effects), that a type fits an expected one (declarations.never and
effects.function-values), that a type may be written in a scope (`Ty.WellFormed`), and what a use
of a generic function asks of the rows that it gives (effects.one-error-type and
effects.passing-to-paired-variables). Each is an instance of `Decidable`, so a check reads it as a
condition and keeps its proof. The text of a type is what a reason shows.
-/

namespace Stilt

/-! ## The text of types, for reasons -/

namespace Check

mutual

/-- A type as a reason shows it, close to how a program writes it. -/
def tyText : Ty → String
  | .int k => k.name
  | .float k => k.name
  | .bool => "bool"
  | .str => "str"
  | .unit => "()"
  | .never => "Never"
  | .record R args => R ++ argsText args
  | .variant T args => T ++ argsText args
  | .list τ => "List<" ++ tyText τ ++ ">"
  | .tuple τs => "(" ++ tysText τs ++ ")"
  | .map κ τ => "Map<" ++ tyText κ ++ ", " ++ tyText τ ++ ">"
  | .set τ => "Set<" ++ tyText τ ++ ">"
  | .param T => "'" ++ T
  | .fn ps r ρ => "fn(" ++ paramsText ps ++ ") -> " ++ tyText r ++ rowText ρ
  | .view τ => "View<" ++ tyText τ ++ ">"
  | .shared τ => "Shared<" ++ tyText τ ++ ">"
  | .value (.int _ n) => toString n
  | .value (.bool b) => toString b

def argsText : List Ty → String
  | [] => ""
  | τ :: τs => "<" ++ tyText τ ++ restText τs ++ ">"

def restText : List Ty → String
  | [] => ""
  | τ :: τs => ", " ++ tyText τ ++ restText τs

def tysText : List Ty → String
  | [] => ""
  | τ :: τs => tyText τ ++ restText τs

def paramsText : List (Mode × Ty) → String
  | [] => ""
  | (m, τ) :: ps => (if m = .inout then "inout " else "") ++ tyText τ ++ ", " ++ paramsText ps

def rowText : Row → String
  | ⟨io, raise, vars, effects, resume⟩ =>
    let labels := (if io then "io " else "") ++ raiseText raise ++ " ".intercalate (vars ++ effects) ++
      (if resume.isSome then " resume" else "")
    if labels.isEmpty then "" else " / {" ++ labels ++ "}"

def raiseText : Option Ty → String
  | none => ""
  | some E => "raise<" ++ tyText E ++ "> "

end

end Check

/-! ## Rows -/

instance (a b : Row) : Decidable (a.Within b) :=
  decidable_of_iff
    ((a.io = true → b.io = true) ∧ (∀ E ∈ a.raise, b.raise = some E) ∧ (∀ v ∈ a.vars, v ∈ b.vars) ∧
      (∀ E ∈ a.effects, E ∈ b.effects) ∧ (∀ p ∈ a.resume, b.resume = some p))
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

instance (ρ : Row) : Decidable ρ.ParamFree :=
  decidable_of_iff (∀ E ∈ ρ.raise, E.params = []) Iff.rfl

instance (τ : Ty) : Decidable τ.Closed := inferInstanceAs (Decidable (∀ ρ ∈ τ.rows, ρ.vars = []))

instance (s : RowSubst) (ρ : Row) : Decidable (ρ.KeepsOneRaise s) :=
  inferInstanceAs (Decidable (_ ∧ ∀ v ∈ ρ.vars, ∀ σ ∈ s.lookup v, σ.resume = none))

instance (s : RowSubst) (τ : Ty) : Decidable (τ.InstantiableBy s) :=
  inferInstanceAs (Decidable (∀ ρ ∈ τ.rows, ρ.KeepsOneRaise s))

/-! ## Types -/

/-- Whether a type is one that a view may view. -/
theorem Ty.viewable_iff {υ : Ty} : υ.viewable = true ↔ υ = .str ∨ ∃ U, υ = .list U := by
  cases υ <;> simp [Ty.viewable]

instance (τ : Ty) : Decidable τ.ViewsViewable :=
  decidable_of_iff (∀ υ ∈ τ.views, υ.viewable = true)
    ⟨fun h υ hυ => Ty.viewable_iff.1 (h υ hυ), fun h υ hυ => Ty.viewable_iff.2 (h υ hυ)⟩

instance (τ : Ty) : Decidable τ.Concrete :=
  inferInstanceAs (Decidable (τ.params = [] ∧ ∀ ρ ∈ τ.rows, ρ.ParamFree))

instance (τ : Ty) : Decidable τ.Ground := inferInstanceAs (Decidable (τ.Closed ∧ τ.Concrete))

instance (scope : RowScope) (τ : Ty) : Decidable (τ.WellFormed scope) :=
  inferInstanceAs (Decidable ((∀ ρ ∈ τ.rows, ∀ v ∈ ρ.vars, v ∈ scope.vars) ∧
    (∀ T ∈ τ.params, T ∈ scope.types.map TypeParam.name) ∧ (∀ ρ ∈ τ.rows, ρ.ParamFree) ∧
      τ.ViewsViewable))

/-- Whether a value of the first type can be used where the second is expected. -/
def Ty.fitsCheck : Ty → Ty → Bool
  | .never, _ => true
  | .fn ps r a, .fn qs s b => decide (ps = qs) && decide (r = s) && decide (a.Within b)
  | σ, τ => decide (σ = τ)

theorem Ty.fitsCheck_iff {σ τ : Ty} : σ.fitsCheck τ = true ↔ Fits σ τ := by
  constructor
  · intro h
    unfold Ty.fitsCheck at h
    split at h
    · exact .never _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact .fn h
    · exact of_decide_eq_true h ▸ .refl _
  · intro h
    cases h with
    | refl =>
      cases σ <;> simp [Ty.fitsCheck, Row.Within.refl]
    | never => simp [Ty.fitsCheck]
    | fn h => simp [Ty.fitsCheck, h]

instance (σ τ : Ty) : Decidable (Fits σ τ) := decidable_of_iff _ Ty.fitsCheck_iff

/-- Types that fit others, position by position. -/
inductive FitsAll : List Ty → List Ty → Prop
  | nil : FitsAll [] []
  | cons {σ τ : Ty} {σs τs : List Ty} : Fits σ τ → FitsAll σs τs → FitsAll (σ :: σs) (τ :: τs)

instance : (σs τs : List Ty) → Decidable (FitsAll σs τs)
  | [], [] => isTrue .nil
  | σ :: σs, τ :: τs =>
    match inferInstanceAs (Decidable (Fits σ τ)), instDecidableFitsAll σs τs with
    | isTrue h, isTrue hs => isTrue (.cons h hs)
    | isFalse h, _ => isFalse fun | .cons h' _ => h h'
    | _, isFalse h => isFalse fun | .cons _ h' => h h'
  | [], _ :: _ | _ :: _, [] => isFalse nofun

/-- Expressions that fit types fit those that the types fit. -/
theorem ExprsFit.trans {D : Decls} {scope : RowScope} {Γ : Ctx} {fx : Effects} :
    ∀ {es : List Expr} {σs τs : List Ty}, ExprsFit D scope Γ fx es σs → FitsAll σs τs →
      ExprsFit D scope Γ fx es τs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons he hf hs, .cons hf' hs' => .cons he (hf.trans hf') (ExprsFit.trans hs hs')

/-! ## Uses of generic functions, and calls -/

namespace Check

variable {scope : RowScope}

/-- A use of a function passes a row variable on to a paired one only with its pairing
(effects.passing-to-paired-variables). -/
def passesOnPairs? (pairing : Pairing scope) (d : FnDecl) (s : RowSubst) :
    Checked (PassesOnPairs scope d s) :=
  if h : ∀ ρ ∈ paramRows (d.params.map Param.sig) ++ [d.row], ∀ v ∈ ρ.vars, ∀ E ∈ ρ.raise,
      ∀ σ ∈ s.lookup v, ∀ r ∈ σ.vars, pairing.passOn r (E.substRows s) = true then
    .ok ⟨fun v E σ r ⟨ρ, hρ, hv, hE⟩ hσ hr => pairing.passOn_sound (h ρ hρ v hv E hE σ hσ r hr)⟩
  else .error "passes a row variable on to a paired one without its pairing"

/-- A call of a callee whose row is `σ` may be made where `fx` holds (effects.missing-effects,
effects.marking and effects.catch-around-row-variables). -/
def callAllowed? (pairing : Pairing scope) (fx : Effects) (σ : Row) : Checked (CallAllowed scope fx σ) :=
  if hw : σ.Within fx.row then
    if hm : σ.raise.isSome = true → fx.marked = true then
      if hp : fx.catching = true → ∀ v ∈ σ.vars, ∃ E ∈ σ.raise, pairing.pairs v E = true then
        if hr : σ.resume = none then
          .ok ⟨hw, hm, fun hc v hv => let ⟨E, hE, h⟩ := hp hc v hv; ⟨E, hE, pairing.pairs_sound h⟩, hr⟩
        else .error "calls the body of an operation that takes control"
      else .error "calls through a row variable inside a `catch` that the signature doesn't pair with its type"
    else .error "calls what can raise without a `try`"
  else .error ("performs" ++ rowText σ ++ ", which doesn't fit" ++ rowText fx.row)

/-- Whether an operation may have a row (`Row.OfOperation`). -/
instance (r : Row) : Decidable r.OfOperation :=
  decidable_of_iff (r.vars = [] ∧ r.resume = none ∧ ∀ E ∈ r.raise, E.Ground)
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- What `HandlerFits` asks of one operation. -/
def Implemented (scope : RowScope) (fx : Effects) (fields : List (Name × Ty)) (control : Option Ty)
    (op : Name × Ty × Ty × Row) : Prop :=
  ∃ ρ, fields.lookup op.1 = some (.fn [(.let, op.2.1)] (control.getD op.2.2.1) ρ) ∧
    ρ.resume = control.map (op.2.2.1, ·) ∧ (∀ E, ρ.raise = some E → op.2.2.2.raise = some E) ∧
      CallAllowed scope fx (ρ.beyond op.2.2.2)

/-- A handler's fields implement each operation of its effect (handlers.handler-literals). -/
def handlerFits? (pairing : Pairing scope) (fx : Effects) (eff : EffectDecl)
    (fields : List (Name × Ty)) (control : Option Ty) :
    Checked (HandlerFits scope fx eff fields control) := do
  let ops ← Checked.all (P := Implemented scope fx fields control) (fun op =>
    match hf : fields.lookup op.1 with
    | some (.fn ps r ρ) =>
      if h : ps = [(.let, op.2.1)] ∧ r = control.getD op.2.2.1 ∧
          ρ.resume = control.map (op.2.2.1, ·) then
        if hr : ∀ E ∈ ρ.raise, op.2.2.2.raise = some E then do
          let ha ← callAllowed? pairing fx (ρ.beyond op.2.2.2)
          return ⟨ρ, by rw [hf, h.1, h.2.1], h.2.2, hr, ha.down⟩
        else .error s!"the handler's `{op.1}` raises an error that its operation doesn't"
      else .error s!"the handler's `{op.1}` hasn't its operation's type"
    | _ => .error s!"the handler implements no `{op.1}`") eff.ops
  return ⟨fun o A B r h => ops.down (o, A, B, r) (mem_of_lookup h)⟩

end Check

end Stilt
