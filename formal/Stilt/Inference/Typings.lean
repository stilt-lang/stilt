import Stilt.Inference.Infer
import Stilt.Instances.Context

/-!
# The typings of a body

`Types` gives a body its types without an order and without unknowns: an expression has a type
when some types of the parts that a program leaves out give it that type. It is what inference
looks for. Each rule is the calculus's (`HasType`), with every expression at exactly its expected
type: a body where a value of type `Never` converts to another type, or where a function's row
grows, has other typings, among which none is the most general.
-/

namespace Stilt.Inference

/-- Each annotated parameter has the type that its annotation writes. -/
def Annotated : List (Name × Option Ty) → List Ty → Prop
  | [], [] => True
  | (_, a) :: ps, τ :: τs => (∀ σ, a = some σ → σ = τ) ∧ Annotated ps τs
  | _, _ => False

section

variable (D : Decls) (scope : RowScope)

mutual

/-- `Types D scope Γ fx t τ`: some types of its parts give the expression `t` the type `τ`. -/
inductive Types : Ctx → Effects → Term → Ty → Prop
  | var {Γ fx x τ m} : Γ.lookup x = some ⟨τ, m⟩ → Types Γ fx (.var x) τ
  | lit {Γ fx p l τ} : l.kind.takes τ = true → l.Fits τ → Types Γ fx (.lit p l) τ
  | const {Γ fx c} : Types Γ fx (.const c) c.type
  | list {Γ fx p es τ} : τ.WellFormed scope → TypesAll Γ fx es (List.replicate es.length τ) →
      Types Γ fx (.list p es) (.list τ)
  | tuple {Γ fx es τs} : TypesAll Γ fx es τs → τs ≠ [] → Types Γ fx (.tuple es) (.tuple τs)
  | use {Γ fx p f d τs} : D.fn? f = some d → d.rowParams = [] →
      TypeArgsFit D scope d.typeParams τs → (d.type.substTys (d.typeArgs τs)).WellFormed scope →
      Types Γ fx (.use p f) (d.type.substTys (d.typeArgs τs))
  | variant {Γ fx p T C es t τs σs} : D.variant? T = some t → τs.length = t.typeParams.length →
      (∀ τ ∈ τs, τ.WellFormed scope) → (t.ctorsAt τs).lookup C = some σs →
      TypesAll Γ fx es σs → Types Γ fx (.variant p T C es) (.variant T τs)
  | closure {Γ fx p q ps row b τs r} : (ps.map Prod.fst).Nodup → Annotated ps τs →
      (Ty.fn (τs.map (.let, ·)) r row).WellFormed scope →
      Types (Γ.freeze.params (closureParams ps τs)) ⟨row, fx.marked, false, r, false, false⟩ b r →
      Types Γ fx (.closure p q ps row b) (.fn (τs.map (.let, ·)) r row)
  | call {Γ fx row f es τs r} : Types Γ fx f (.fn (τs.map (.let, ·)) r row) → TypesAll Γ fx es τs →
      CallAllowed scope fx row → Types Γ fx (.call row f es) r
  | bind {Γ fx m x ann e b τ τ'} : τ.WellFormed scope → (∀ σ, ann = some σ → σ = τ) →
      Types Γ fx e τ → Types (Γ.bind x ⟨τ, m⟩) fx b τ' → Types Γ fx (.bind m x ann e b) τ'
  | seq {Γ fx a b τ} : Types Γ fx a .unit → Types Γ fx b τ → Types Γ fx (.seq a b) τ
  | ite {Γ fx c a b τ} : τ.WellFormed scope → Types Γ fx c .bool → Types Γ fx a τ → Types Γ fx b τ →
      Types Γ fx (.ite c a b) τ
  | binary {Γ fx o a b τ} : Types Γ fx a τ → Types Γ fx b τ →
      OpFits D scope ((o.at? τ).getD .not) [τ, τ] (o.result τ) →
      Types Γ fx (.binary o a b) (o.result τ)
  | field {Γ fx e f R args r τ} : Types Γ fx e (.record R args) → D.record? R = some r →
      args.length = r.typeParams.length → (r.fieldsAt args).lookup f = some τ →
      Types Γ fx (.field e f) τ
  | elem {Γ fx e f τs τ} : Types Γ fx e (.tuple τs) → (positions τs).lookup f = some τ →
      Types Γ fx (.field e f) τ
  | index {Γ fx e i τ} : Types Γ fx e (.list τ) → Types Γ fx i .i64 → Types Γ fx (.index e i) τ
  | len {Γ fx e τ} : Types Γ fx e (.list τ) → Types Γ fx (.len e) .i64
  | push {Γ fx x e τ} : Γ.lookup x = some ⟨.list τ, true⟩ → Types Γ fx e τ →
      Types Γ fx (.push x e) .unit
  | forIn {Γ fx x e b τ} : τ.WellFormed scope → Types Γ fx e (.list τ) →
      Types (Γ.bind x ⟨τ, false⟩) fx.inLoop b .unit → Types Γ fx (.forIn x e b) .unit
  | range {Γ fx x i a b body k} : Types Γ fx a (.int k) → Types Γ fx b (.int k) →
      Types (Γ.bind x ⟨.int k, false⟩) fx.inLoop body .unit → Types Γ fx (.range x i a b body) .unit
  | stop {Γ fx} : Types Γ fx .stop .never

/-- Each expression has the type at its place. -/
inductive TypesAll : Ctx → Effects → Terms → List Ty → Prop
  | nil {Γ fx} : TypesAll Γ fx .nil []
  | cons {Γ fx e es τ τs} : Types Γ fx e τ → TypesAll Γ fx es τs →
      TypesAll Γ fx (.cons e es) (τ :: τs)

end

end

variable {D : Decls} {scope : RowScope}

theorem TypesAll.length_eq {Γ : Ctx} {fx : Effects} : ∀ {es : Terms} {τs : List Ty},
    TypesAll D scope Γ fx es τs → τs.length = es.length
  | .nil, _, .nil => rfl
  | .cons _ _, _, .cons _ h => congrArg Nat.succ h.length_eq

end Stilt.Inference
