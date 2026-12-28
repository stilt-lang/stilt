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

/-- The `U` of the `Option<U>` that a read through an `Option` gives, where the field has the type
`τ`: a field that is an `Option` already adds no level (types.option-field-types). -/
def Ty.inOption (τ : Ty) : Ty := (Ty.option? τ).getD τ

/-- `Reads D scope f σ τ`: the access to the field `f` on a value of the type `σ` has the type `τ`.
On a record or a tuple it is the field's (types.field-access), and on an `Option` it is what the
access gives on the value inside, in an `Option` once (types.fields-through-option and
types.option-field-types). -/
inductive Reads (D : Decls) (scope : RowScope) (f : Name) : Ty → Ty → Prop
  | here {σ τ} : (sigs D).fieldOf f σ = some τ → Reads D scope f σ τ
  | option {σ τ} : D.IsOption optionName → Reads D scope f σ τ → (Ty.inOption τ).WellFormed scope →
      Reads D scope f σ.option (Ty.inOption τ).option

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
  /-- A record literal gives each field once, each at its type (expressions.struct-literal-fields). -/
  | record {Γ fx p R fs es r τs σs} : D.record? R = some r → τs.length = r.typeParams.length →
      (∀ τ ∈ τs, τ.WellFormed scope) → fs.Perm (r.fields.map Prod.fst) →
      fieldTypes (r.fieldsAt τs) fs = some σs → TypesAll Γ fx es σs →
      Types Γ fx (.record p R fs es) (.record R τs)
  | closure {Γ fx p q ps row b τs r} : (ps.map Prod.fst).Nodup → Annotated ps τs →
      (Ty.fn (τs.map (.let, ·)) r row).WellFormed scope →
      Types (Γ.freeze.params (closureParams ps τs)) ⟨row, fx.marked, false, r, false, false⟩ b r →
      Types Γ fx (.closure p q ps row b) (.fn (τs.map (.let, ·)) r row)
  /-- A key path is the closure it means (expressions.key-paths). -/
  | keyPath {Γ fx p q row x b τ} : Types Γ fx (.closure p q [(x, none)] row b) τ →
      Types Γ fx (.keyPath p q row x b) τ
  | call {Γ fx row f es τs r} : Types Γ fx f (.fn (τs.map (.let, ·)) r row) → TypesAll Γ fx es τs →
      CallAllowed scope fx row → Types Γ fx (.call row f es) r
  | bind {Γ fx m x ann e b τ τ'} : τ.WellFormed scope → (∀ σ, ann = some σ → σ = τ) →
      Types Γ fx e τ → Types (Γ.bind x ⟨τ, m⟩) fx b τ' → Types Γ fx (.bind m x ann e b) τ'
  | seq {Γ fx a b τ} : Types Γ fx a .unit → Types Γ fx b τ → Types Γ fx (.seq a b) τ
  | ite {Γ fx c a b τ} : τ.WellFormed scope → Types Γ fx c .bool → Types Γ fx a τ → Types Γ fx b τ →
      Types Γ fx (.ite c a b) τ
  /-- The arms of a match have one type, that of the match (patterns.arm-types), and cover the type
  of its scrutinee (patterns.non-exhaustive-matches). A match without arms, which its scrutinee's
  type has no value for, has the type `Never`. -/
  | «match» {Γ fx p e as σ τ} : τ.WellFormed scope → Types Γ fx e σ → Exhaustive D as.rows [σ] →
      (as = .nil → τ = .never) → TypesArms Γ fx σ as τ → Types Γ fx (.match p e as) τ
  | binary {Γ fx o a b τ} : Types Γ fx a τ → Types Γ fx b τ →
      OpFits D scope ((o.at? τ).getD .not) [τ, τ] (o.result τ) →
      Types Γ fx (.binary o a b) (o.result τ)
  | field {Γ fx e f σ τ} : Types Γ fx e σ → Reads D scope f σ τ → Types Γ fx (.field e f) τ
  | index {Γ fx e i τ} : Types Γ fx e (.list τ) → Types Γ fx i .i64 → Types Γ fx (.index e i) τ
  | len {Γ fx e τ} : Types Γ fx e (.list τ) → Types Γ fx (.len e) .i64
  | push {Γ fx x e τ} : Γ.lookup x = some ⟨.list τ, true⟩ → Types Γ fx e τ →
      Types Γ fx (.push x e) .unit
  | forIn {Γ fx x e b τ} : τ.WellFormed scope → Types Γ fx e (.list τ) →
      Types (Γ.bind x ⟨τ, false⟩) fx.inLoop b .unit → Types Γ fx (.forIn x e b) .unit
  | range {Γ fx x i a b body k} : Types Γ fx a (.int k) → Types Γ fx b (.int k) →
      Types (Γ.bind x ⟨.int k, false⟩) fx.inLoop body .unit → Types Γ fx (.range x i a b body) .unit
  | assign {Γ fx p e τ} : PlaceTypes Γ fx p τ → Types Γ fx e τ → Types Γ fx (.assign p e) .unit
  | stop {Γ fx} : Types Γ fx .stop .never
  /-- A hole has whatever type its context expects (declarations.typed-holes). -/
  | hole {Γ fx p τ} : Types Γ fx (.hole p) τ

/-- Each expression has the type at its place. -/
inductive TypesAll : Ctx → Effects → Terms → List Ty → Prop
  | nil {Γ fx} : TypesAll Γ fx .nil []
  | cons {Γ fx e es τ τs} : Types Γ fx e τ → TypesAll Γ fx es τs →
      TypesAll Γ fx (.cons e es) (τ :: τs)

/-- Each arm's pattern matches a `σ`, its guard is a `bool`, and its body has the type `τ`, where
the names of the pattern have the types that it gives them (patterns.pattern-types). -/
inductive TypesArms : Ctx → Effects → Ty → Arms → Ty → Prop
  | nil {Γ fx σ τ} : TypesArms Γ fx σ .nil τ
  | cons {Γ fx σ τ p b as σs} : PatFits D p σ σs → p.hasConst = false → p.binders.Nodup →
      Types (Γ.bindAll p.binders σs) fx b τ → TypesArms Γ fx σ as τ → TypesArms Γ fx σ (.cons p b as) τ
  | guarded {Γ fx σ τ p g b as σs} : PatFits D p σ σs → p.hasConst = false → p.binders.Nodup →
      Types (Γ.bindAll p.binders σs) fx g .bool → Types (Γ.bindAll p.binders σs) fx b τ →
      TypesArms Γ fx σ as τ → TypesArms Γ fx σ (.guarded p g b as) τ

/-- `PlaceTypes D scope Γ fx t τ`: `t` is a place of the type `τ` that can be modified: a `var`, a
field of a place that is a record or a tuple, or an element of one that is a list (modes.places).
No rule goes through an `Option` (types.option-field-not-place). -/
inductive PlaceTypes : Ctx → Effects → Term → Ty → Prop
  | var {Γ fx x τ} : Γ.lookup x = some ⟨τ, true⟩ → PlaceTypes Γ fx (.var x) τ
  | field {Γ fx e f σ τ} : PlaceTypes Γ fx e σ → (sigs D).fieldOf f σ = some τ →
      PlaceTypes Γ fx (.field e f) τ
  | index {Γ fx e i τ} : PlaceTypes Γ fx e (.list τ) → Types Γ fx i .i64 → PlaceTypes Γ fx (.index e i) τ

end

end

variable {D : Decls} {scope : RowScope}

theorem TypesAll.length_eq {Γ : Ctx} {fx : Effects} : ∀ {es : Terms} {τs : List Ty},
    TypesAll D scope Γ fx es τs → τs.length = es.length
  | .nil, _, .nil => rfl
  | .cons _ _, _, .cons _ h => congrArg Nat.succ h.length_eq

end Stilt.Inference
