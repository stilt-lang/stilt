import Stilt.Check.DeclsFunctions
import Stilt.Check.DeclsTraits

/-!
# Checking declarations

`wellFormed` checks everything that `Decls.WellFormed` asks of a program's declarations, and gives a
proof of it or the first rule that fails, with the declaration that fails it. Each check is a
decision, but for two: a constant's value is typed by the checker of bodies, and a type that may
have a structural impl counts as one that has it (`nameClashes`).
-/

namespace Stilt.Check

/-! ## Constants -/

/-- Whether an operation with `n` operands is one of a constant expression. -/
private def constantOp : Op → Nat → Bool
  | .str _, 0 | .float .., 0 | .neg _, 1 | .fneg _, 1 | .tuple, _ => true
  | o, _ => o.isIntegerOperator

private theorem constantOp_sound {o : Op} {es : List Expr} (ho : constantOp o es.length = true)
    (hes : ExprsConstant es) : (Expr.op o es).IsConstant := by
  by_cases hi : o.isIntegerOperator = true
  · exact .operator hi hes
  · unfold constantOp at ho
    split at ho
    · obtain rfl := List.length_eq_zero_iff.1 ‹_›; exact .str
    · obtain rfl := List.length_eq_zero_iff.1 ‹_›; exact .float
    · obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 ‹_›
      cases hes with | cons h _ => exact .neg h
    · obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 ‹_›
      cases hes with | cons h _ => exact .fneg h
    · exact .tuple hes
    · exact absurd ho hi

mutual

/-- Whether an expression is a constant one (`Expr.IsConstant`). -/
private def isConstant : Expr → Bool
  | .int _ | .bool _ | .unit | .var _ => true
  | .op o es => constantOp o es.length && areConstant es
  | .list _ es | .variant _ _ _ es => areConstant es
  | .record _ _ fields => fieldsConstant fields
  | _ => false

private def areConstant : List Expr → Bool
  | [] => true
  | e :: es => isConstant e && areConstant es

private def fieldsConstant : List (Name × Expr) → Bool
  | [] => true
  | (_, e) :: fields => isConstant e && fieldsConstant fields

end

mutual

private theorem isConstant_sound : ∀ {e : Expr}, isConstant e = true → e.IsConstant
  | .int _, _ => .int
  | .bool _, _ => .bool
  | .unit, _ => .unit
  | .var _, _ => .const
  | .op o es, h => by
    simp only [isConstant, Bool.and_eq_true] at h
    exact constantOp_sound h.1 (areConstant_sound h.2)
  | .list _ es, h => .list (areConstant_sound (by simpa [isConstant] using h))
  | .variant _ _ _ es, h => .variant (areConstant_sound (by simpa [isConstant] using h))
  | .record _ _ fields, h => .record (fieldsConstant_sound (by simpa [isConstant] using h))

private theorem areConstant_sound : ∀ {es : List Expr}, areConstant es = true → ExprsConstant es
  | [], _ => .nil
  | e :: es, h => by
    simp only [areConstant, Bool.and_eq_true] at h
    exact .cons (isConstant_sound h.1) (areConstant_sound h.2)

private theorem fieldsConstant_sound :
    ∀ {fields : List (Name × Expr)}, fieldsConstant fields = true → FieldsConstant fields
  | [], _ => .nil
  | (_, e) :: fields, h => by
    simp only [fieldsConstant, Bool.and_eq_true] at h
    exact .cons (isConstant_sound h.1) (fieldsConstant_sound h.2)

end

/-- What `Decls.ConstsTyped` asks of the constant `c`, declared after those of `pre`. -/
private def ConstTyped (D : Decls) (pre : List ConstDecl) (c : ConstDecl) : Prop :=
  c.value.IsConstant ∧ c.type.WellFormed .closed ∧
    Fitting D .closed (constCtx pre) (Effects.body Row.pure .never) c.value c.type

/-- Checks the constants of `cs`, declared after those of `pre`. -/
private def constsAfter {D : Decls} (check : BodyChecker D) : (pre cs : List ConstDecl) →
    Checked (∀ a c b, cs = a ++ c :: b → ConstTyped D (pre ++ a) c)
  | _, [] => .ok ⟨by simp⟩
  | pre, c :: cs => do
    let ⟨h₁⟩ ← Checked.of (isConstant c.value = true) fun _ => s!"{c.name} is no constant expression"
    let ⟨h₂⟩ ← Checked.of (c.type.WellFormed .closed) fun _ => s!"the type of {c.name}"
    let ⟨h₃⟩ ← Checked.within s!"the constant {c.name}" (check.const pre c)
    let ⟨hs⟩ ← constsAfter check (pre ++ [c]) cs
    return ⟨fun a c' b he => by
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        rw [List.append_nil, ← he.1]
        exact ⟨isConstant_sound h₁, h₂, h₃⟩
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at he
        have := hs a c' b he.2
        rwa [List.append_assoc, List.singleton_append, he.1] at this⟩

/-- Checks that each constant's value is a constant expression of its type
(`Decls.ConstsTyped`). -/
def constsTyped {D : Decls} (check : BodyChecker D) : Checked D.ConstsTyped := do
  let ⟨h⟩ ← constsAfter check [] D.consts
  return ⟨fun pre c post he => h pre c post he⟩

/-! ## The effects that rows name -/

instance (D : Decls) (τ : Ty) : Decidable (τ.EffectsIn D) := by unfold Ty.EffectsIn; infer_instance

/-- Checks that declared types name declared effects (`Decls.EffectsDeclared`). -/
def effectsDeclared (D : Decls) : Checked D.EffectsDeclared := do
  let why := fun what n => s!"{what} {n} names an effect that the program doesn't declare"
  let ⟨h₁⟩ ← Checked.each (fun r : RecordDecl => ∀ f ∈ r.fields, f.2.EffectsIn D)
    (fun r => why "a field of" r.name) D.records
  let ⟨h₂⟩ ← Checked.each (fun t : VariantDecl => ∀ c ∈ t.ctors, ∀ τ ∈ c.2, τ.EffectsIn D)
    (fun t => why "a payload of" t.name) D.variants
  let ⟨h₃⟩ ← Checked.each (fun d : FnDecl => d.type.EffectsIn D)
    (fun d => why "the signature of" d.name) D.fns
  let ⟨h₄⟩ ← Checked.each
    (fun e : EffectDecl => ∀ o ∈ e.ops, (Ty.fn [(.let, o.2.1)] o.2.2.1 o.2.2.2).EffectsIn D)
    (fun e => why "an operation of" e.name) D.effects
  let ⟨h₅⟩ ← Checked.each (fun t : TraitDecl => ∀ m ∈ t.methods, m.2.EffectsIn D)
    (fun t => why "a method of" t.name) D.traits
  return ⟨h₁, h₂, h₃, h₄, h₅⟩

/-! ## The types that declarations write -/

private structure Records (D : Decls) : Prop where
  names : (D.records.map (·.name)).Nodup
  fields : ∀ r ∈ D.records, (r.fields.map Prod.fst).Nodup
  closed : ∀ r ∈ D.records, ∀ f ∈ r.fields, f.2.Closed
  rows : ∀ r ∈ D.records, ∀ f ∈ r.fields, ∀ ρ ∈ f.2.rows, ρ.ParamFree
  params : ∀ r ∈ D.records, ∀ f ∈ r.fields, ∀ T ∈ f.2.params, T ∈ r.typeParams

private def records (D : Decls) : Checked (Records D) := do
  let ⟨h₁⟩ ← Checked.nodup "records" (D.records.map (·.name))
  let ⟨h₂⟩ ← Checked.each (fun r : RecordDecl => (r.fields.map Prod.fst).Nodup)
    (fun r => s!"{r.name} has a field twice") D.records
  let ⟨h₃⟩ ← Checked.each (fun r : RecordDecl => ∀ f ∈ r.fields, f.2.Closed)
    (fun r => s!"a field of {r.name} names a row variable") D.records
  let ⟨h₄⟩ ← Checked.each (fun r : RecordDecl => ∀ f ∈ r.fields, ∀ ρ ∈ f.2.rows, ρ.ParamFree)
    (fun r => s!"a field of {r.name} has a type parameter in its error type") D.records
  let ⟨h₅⟩ ← Checked.each (fun r : RecordDecl => ∀ f ∈ r.fields, ∀ T ∈ f.2.params, T ∈ r.typeParams)
    (fun r => s!"a field of {r.name} names a type parameter that it doesn't declare") D.records
  return ⟨h₁, h₂, h₃, h₄, h₅⟩

private structure Variants (D : Decls) : Prop where
  names : (D.variants.map (·.name)).Nodup
  ctors : ∀ t ∈ D.variants, (t.ctors.map Prod.fst).Nodup
  closed : ∀ t ∈ D.variants, ∀ c ∈ t.ctors, ∀ τ ∈ c.2, τ.Closed
  rows : ∀ t ∈ D.variants, ∀ c ∈ t.ctors, ∀ τ ∈ c.2, ∀ ρ ∈ τ.rows, ρ.ParamFree
  params : ∀ t ∈ D.variants, ∀ c ∈ t.ctors, ∀ τ ∈ c.2, ∀ T ∈ τ.params, T ∈ t.typeParams

private def variants (D : Decls) : Checked (Variants D) := do
  let ⟨h₁⟩ ← Checked.nodup "variant types" (D.variants.map (·.name))
  let ⟨h₂⟩ ← Checked.each (fun t : VariantDecl => (t.ctors.map Prod.fst).Nodup)
    (fun t => s!"{t.name} has a variant twice") D.variants
  let ⟨h₃⟩ ← Checked.each (fun t : VariantDecl => ∀ c ∈ t.ctors, ∀ τ ∈ c.2, τ.Closed)
    (fun t => s!"a payload of {t.name} names a row variable") D.variants
  let ⟨h₄⟩ ← Checked.each
    (fun t : VariantDecl => ∀ c ∈ t.ctors, ∀ τ ∈ c.2, ∀ ρ ∈ τ.rows, ρ.ParamFree)
    (fun t => s!"a payload of {t.name} has a type parameter in its error type") D.variants
  let ⟨h₅⟩ ← Checked.each
    (fun t : VariantDecl => ∀ c ∈ t.ctors, ∀ τ ∈ c.2, ∀ T ∈ τ.params, T ∈ t.typeParams)
    (fun t => s!"a payload of {t.name} names a type parameter that it doesn't declare") D.variants
  return ⟨h₁, h₂, h₃, h₄, h₅⟩

private structure Functions (D : Decls) : Prop where
  names : (D.fns.map (·.name)).Nodup
  params : ∀ d ∈ D.fns, (d.params.map Param.name).Nodup
  rowParams : ∀ d ∈ D.fns, d.rowParams.Nodup
  typeParams : ∀ d ∈ D.fns, (d.typeParams.map TypeParam.name).Nodup
  signatures : ∀ d ∈ D.fns, d.type.WellFormed d.scope
  implicitRows : ∀ d ∈ D.fns, d.ImplicitRows

private def functions (D : Decls) : Checked (Functions D) := do
  let ⟨h₁⟩ ← Checked.nodup "functions" (D.fns.map (·.name))
  let ⟨h₂⟩ ← Checked.each (fun d : FnDecl => (d.params.map Param.name).Nodup)
    (fun d => s!"{d.name} has a parameter twice") D.fns
  let ⟨h₃⟩ ← Checked.each (fun d : FnDecl => d.rowParams.Nodup)
    (fun d => s!"{d.name} has a row variable twice") D.fns
  let ⟨h₄⟩ ← Checked.each (fun d : FnDecl => (d.typeParams.map TypeParam.name).Nodup)
    (fun d => s!"{d.name} has a type parameter twice") D.fns
  let ⟨h₅⟩ ← Checked.each (fun d : FnDecl => d.type.WellFormed d.scope)
    (fun d => s!"the signature of {d.name} isn't well formed") D.fns
  let ⟨h₆⟩ ← Checked.each (fun d : FnDecl => d.ImplicitRows)
    (fun d => s!"the implicit row variables of {d.name} are out of place") D.fns
  return ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

private structure Traits (D : Decls) : Prop where
  traits : ∀ t ∈ D.traits, t.WellFormed
  impls : ∀ i ∈ D.traitImpls, i.Implements D
  coherent : (D.traitImpls.map fun i => (i.trait, i.type)).Nodup
  members : ∀ i ∈ D.traitImpls, ∀ d ∈ i.fns,
    ∃ t, D.trait? i.trait = some t ∧ d.name ∈ t.methods.map Prod.fst
  fields : ∀ i ∈ D.traitImpls, ∀ p ∈ i.typeParams, p.fields = []

private def traits (D : Decls) : Checked (Traits D) := do
  let ⟨h₁⟩ ← Checked.each (fun t : TraitDecl => t.WellFormed)
    (fun t => s!"the trait {t.name} isn't well formed") D.traits
  let ⟨h₂⟩ ← Checked.all (implements D) D.traitImpls
  let ⟨h₃⟩ ← Checked.of (D.traitImpls.map fun i => (i.trait, i.type)).Nodup
    fun _ => "a trait has two impls for one type"
  let ⟨h₄⟩ ← Checked.each (fun i : TraitImpl => ∀ d ∈ i.fns,
      (D.trait? i.trait).any (fun t => (t.methods.map Prod.fst).contains d.name) = true)
    (fun i => s!"an impl of {i.trait} has a member that its trait doesn't declare") D.traitImpls
  let ⟨h₅⟩ ← Checked.each (fun i : TraitImpl => ∀ p ∈ i.typeParams, p.fields.isEmpty = true)
    (fun i => s!"a parameter of an impl of {i.trait} has a record bound") D.traitImpls
  return ⟨h₁, h₂, h₃, fun i hi d hd => by
      obtain ⟨t, ht, h⟩ := (Option.any_eq_true _ _).1 (h₄ i hi d hd)
      exact ⟨t, ht, List.contains_iff_mem.1 h⟩,
    fun i hi p hp => List.isEmpty_iff.1 (h₅ i hi p hp)⟩

/-! ## Every rule -/

/-- Checks a program's declarations, their constants' values with `check`. -/
def wellFormed {D : Decls} (check : BodyChecker D) : Checked D.WellFormed := do
  let ⟨r⟩ ← records D
  let ⟨v⟩ ← variants D
  let ⟨f⟩ ← functions D
  let ⟨self⟩ ← receivers D
  let ⟨t⟩ ← traits D
  let ⟨types⟩ ← Checked.nodup "types, traits or effects" D.typeNames
  let ⟨ops⟩ ← Checked.each
    (fun e : EffectDecl => e.ops.isEmpty = false ∧ (e.ops.map Prod.fst).Nodup)
    (fun e => s!"the effect {e.name} has no operation, or one twice") D.effects
  let ⟨effects⟩ ← effectsDeclared D
  let ⟨constNames⟩ ← Checked.nodup "constants" (D.consts.map (·.name))
  let ⟨constTypes⟩ ← Checked.each (fun c : ConstDecl => c.type.params = [])
    (fun c => s!"the type of {c.name} names a type parameter") D.consts
  let ⟨consts⟩ ← constsTyped check
  let ⟨constValues⟩ ← Checked.of D.ConstsHaveValues fun _ =>
    s!"the constant {((constsWithoutValue D D.consts.reverse).map Prod.fst).getLast?.getD ""} has no value"
  let ⟨clashes⟩ ← nameClashes D
  let ⟨bounds⟩ ← boundArgs D
  let ⟨members⟩ ← memberTypes D
  return ⟨{
    recordNames := r.names, fieldNames := r.fields, fieldsClosed := r.closed, fieldRows := r.rows
    variantNames := v.names, ctorNames := v.ctors, payloadsClosed := v.closed, payloadRows := v.rows
    paramsDeclared := ⟨r.params, v.params⟩
    fnNames := f.names, paramNames := f.params, rowParams := f.rowParams, typeParams := f.typeParams
    signatures := f.signatures, implicitRows := f.implicitRows, receivers := self
    traits := t.traits, traitImpls := t.impls, coherent := t.coherent, implMembers := t.members
    implFields := t.fields, typeNames := types
    effectOps := fun e he => ⟨fun h => by have := (ops e he).1; simp [h] at this, (ops e he).2⟩
    effectsDeclared := effects, constNames := constNames, constTypes := constTypes, consts := consts
    constValues := constValues, nameClashes := clashes, boundArgs := bounds, memberTypes := members }⟩

end Stilt.Check
