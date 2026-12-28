import Stilt.Staging.Arms

/-!
# Function types with type parameters of their own

A polymorphic function type `fn<T: B, …>(…) -> … / row` in the main calculus, whose types have
none: the argument given for one is checked once, with the type's parameters rigid
(polymorphism.rigid-types), as a generic body is with its own. `PolyFn.Accepts.instance` proves
that each use of the value then has the type that instantiating the parameters gives
(polymorphism.instantiation), so a function with a parameter of such a type is, in the calculus,
one with a parameter for each of its uses, given the argument's instances
(`PolyFn.Accepts.call`). A type that fixes a rigid type, or doesn't name it, is refused
(`PolyFn.names_of_fits`), and so is any local (`PolyFn.local_refused`).
-/

namespace Stilt

/-- A polymorphic function type `fn<T: B, …>(params) -> result / row`
(polymorphism.function-types). -/
structure PolyFn where
  typeParams : List TypeParam
  params : List (Mode × Ty)
  result : Ty
  row : Row

/-- The type parameters that the bounds of one name. -/
def TypeParam.named (p : TypeParam) : List Name :=
  p.args.flatMap (·.2.flatMap Ty.params) ++ p.fields.flatMap (·.2.params)

/-- The names of the type parameters in scope. -/
def RowScope.typeNames (scope : RowScope) : List Name := scope.types.map TypeParam.name

/-- A scope whose bounds name its own type parameters alone. -/
def RowScope.BoundsNamed (scope : RowScope) : Prop :=
  ∀ p ∈ scope.types, ∀ T ∈ p.named, T ∈ scope.typeNames

/-- A context whose types name type parameters of the scope alone. -/
def Ctx.NamedIn (Γ : Ctx) (scope : RowScope) : Prop :=
  ∀ xb ∈ Γ, ∀ T ∈ xb.2.type.params, T ∈ scope.typeNames

namespace PolyFn

/-- The function type, with its type parameters as they stand in it. -/
def type (P : PolyFn) : Ty := .fn P.params P.result P.row

def names (P : PolyFn) : List Name := P.typeParams.map TypeParam.name

end PolyFn

/-- The scope of an argument given for a polymorphic function type: its type parameters are
rigid there, each a type about which only its bounds are known (polymorphism.rigid-types). -/
def RowScope.withRigid (scope : RowScope) (P : PolyFn) : RowScope :=
  { scope with types := P.typeParams ++ scope.types }

/-- **A polymorphic function type that may be written** (polymorphism.function-types): its type
parameters have names of their own, which no type parameter in scope has (E0208), and each is in
a parameter type or the result (E0339). Each is a type parameter, never a value parameter, and
each bound is a trait given all its arguments. It writes no row variable but those in scope.

Missing from polymorphism.function-types: a constructor trait among the bounds (E0337), and packs
and member types among the parameters, which the calculus has no name for. -/
structure PolyFn.WellFormed (D : Decls) (scope : RowScope) (P : PolyFn) : Prop where
  distinct : P.names.Nodup
  unshadowed : ∀ T ∈ P.names, T ∉ scope.typeNames
  used : ∀ T ∈ P.names, T ∈ P.type.params
  types : ∀ p ∈ P.typeParams, p.value = none
  bounds : ∀ p ∈ P.typeParams, ∀ B ∈ p.bounds, ∀ t, D.trait? B = some t →
    ((p.argsOf B).getD []).length = t.params.length
  boundsNamed : ∀ p ∈ P.typeParams, ∀ T ∈ p.named, T ∈ (scope.withRigid P).typeNames
  type : P.type.WellFormed (scope.withRigid P)

/-- The expressions that may be given for a polymorphic function type (polymorphism.arguments): a
generic function named as a value, `Trait.m` among them, and a closure literal. The third kind, a
value of the same polymorphic function type, is a parameter's name, which stands for the argument
given to it (`PolyFn.Same.instance`). -/
def Expr.isPolyArgument : Expr → Bool
  | .fnRef .. | .method .. | .closure .. => true
  | _ => false

/-- **An argument that a polymorphic function type accepts** (polymorphism.arguments and
polymorphism.rigid-types): one of the kinds above, whose type, checked with the type parameters
rigid, is the expected one. -/
def PolyFn.Accepts (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : Effects) (e : Expr) (P : PolyFn) : Prop :=
  e.isPolyArgument = true ∧ ∃ τ, HasType D (scope.withRigid P) Γ fx e τ ∧ Fits τ P.type

/-! ## Instances -/

/-- What a use of the value gives the type parameters: the types `σs`, beside the instance `s` of
the body around it. -/
def PolyFn.at (P : PolyFn) (s : TySubst) (σs : List Ty) : TySubst := P.names.zip σs ++ s

/-- The types that a use may give the type parameters: one for each, which meets its bounds, or
the use is E0318 (polymorphism.instantiation). A bound's arguments are at the instance. -/
structure PolyFn.InstanceAt (D : Decls) (scope' : RowScope) (s : TySubst) (P : PolyFn) (σs : List Ty) : Prop where
  length : σs.length = P.typeParams.length
  ground : ∀ σ ∈ σs, σ.Ground
  viewable : ∀ σ ∈ σs, σ.ViewsViewable
  meets : ∀ p ∈ P.typeParams, ∀ σ, (P.at s σs).lookup p.name = some σ →
    (∀ B ∈ p.bounds, Satisfies D scope' σ B ∧
      ∀ as, p.argsOf B = some as → TraitArgs D scope' σ B (as.map (Ty.substTys (P.at s σs)))) ∧
    (∀ fT ∈ p.fields, FieldOf D scope' σ fT.1 (fT.2.substTys (P.at s σs))) ∧
      p.takes scope'.types σ = true

variable {D : Decls} {scope scope' : RowScope} {s : TySubst} {P Q : PolyFn} {σs : List Ty}

theorem lookup_zip_none : ∀ {ks : List Name} {bs : List Ty} {k : Name}, k ∉ ks → (ks.zip bs).lookup k = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k' :: ks, b :: bs, k, h => by
    rw [List.zip_cons_cons, List.lookup_cons,
      show (k == k') = false from beq_eq_false_iff_ne.2 fun e => h (e ▸ .head _)]
    exact lookup_zip_none fun hk => h (.tail _ hk)

/-- A name that is none of the type's parameters keeps what the body around gives it. -/
theorem PolyFn.at_other {T : Name} (h : T ∉ P.names) : (P.at s σs).lookup T = s.lookup T := by
  rw [PolyFn.at, List.lookup_append, lookup_zip_none h]; rfl

/-- A type that names none of the type's parameters has one instance, whatever the use gives
them. -/
theorem PolyFn.at_unnamed {τ : Ty} (h : ∀ T ∈ τ.params, T ∉ P.names) : τ.substTys (P.at s σs) = τ.substTys s :=
  Staging.substTys_agree τ fun T hT => PolyFn.at_other (h T hT)

theorem PolyFn.WellFormed.outer (hP : P.WellFormed D scope) {T : Name} (h : T ∈ scope.typeNames) : T ∉ P.names :=
  fun hT => hP.unshadowed T hT h

theorem PolyFn.at_ctx (hP : P.WellFormed D scope) {Γ : Ctx} (hΓ : Γ.NamedIn scope) :
    Γ.substTys (P.at s σs) = Γ.substTys s := by
  unfold Ctx.substTys
  refine List.map_congr_left fun xb hxb => ?_
  simp only [Prod.map, Binding.substTys, PolyFn.at_unnamed fun T hT => hP.outer (hΓ xb hxb T hT)]

/-- An instance of the body around the argument, and types for the rigid ones that meet their
bounds, are an instance of the argument's scope. -/
theorem PolyFn.InstanceAt.fits (hs : s.Fits D scope scope') (hn : scope.BoundsNamed)
    (hP : P.WellFormed D scope) (hσ : P.InstanceAt D scope' s σs) :
    (P.at s σs).Fits D (scope.withRigid P) scope' := by
  have own : ∀ p ∈ P.typeParams, ∃ σ, (P.at s σs).lookup p.name = some σ := fun p hp => by
    have : ((P.names.zip σs).lookup p.name).isSome :=
      List.lookup_zip_isSome (List.mem_map_of_mem hp) (by simpa [PolyFn.names] using hσ.length)
    obtain ⟨σ, h⟩ := Option.isSome_iff_exists.1 this
    exact ⟨σ, by rw [PolyFn.at, List.lookup_append, h]; rfl⟩
  have old : ∀ p ∈ scope.types, (P.at s σs).lookup p.name = s.lookup p.name := fun p hp =>
    PolyFn.at_other (hP.outer (List.mem_map_of_mem hp))
  have named : ∀ p ∈ scope.types, ∀ τ : Ty, (∀ T ∈ τ.params, T ∈ p.named) →
      τ.substTys (P.at s σs) = τ.substTys s := fun p hp τ h =>
    PolyFn.at_unnamed fun T hT => hP.outer (hn p hp T (h T hT))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, hs.vars, hs.pairs, hs.passOn, fun p hp σ hl => ?_,
    fun p hp σ hl => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact hσ.ground _ (List.of_mem_zip hp).2
    · exact hs.ground p hp
  · rcases List.mem_append.1 hp with hp | hp
    · exact hσ.viewable _ (List.of_mem_zip hp).2
    · exact hs.viewable p hp
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨σ, hl⟩ := own p hp
      exact ⟨σ, hl, (hσ.meets p hp σ hl).1⟩
    · obtain ⟨σ, hl, hb⟩ := hs.covers p hp
      refine ⟨σ, by rw [old p hp, hl], fun B hB => ⟨(hb B hB).1, fun as has => ?_⟩⟩
      rw [List.map_congr_left fun τ hτ => named p hp τ fun T hT => List.mem_append_left _
        (List.mem_flatMap.2 ⟨_, mem_of_lookup has, List.mem_flatMap.2 ⟨τ, hτ, hT⟩⟩)]
      exact (hb B hB).2 as has
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hσ.meets p hp σ hl).2.1
    · intro fT hfT
      rw [named p hp _ fun T hT => List.mem_append_right _ (List.mem_flatMap.2 ⟨fT, hfT, hT⟩)]
      exact hs.records p hp σ (by rw [← old p hp, hl]) fT hfT
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hσ.meets p hp σ hl).2.2
    · exact hs.args p hp σ (by rw [← old p hp, hl])

/-- **An argument checked once has the type of every use** (polymorphism.instantiation and
polymorphism.rigid-types): accepted with the type's parameters rigid, it has, at each use, the type
that the use's types give, in the scope around it. So each use may take other types, as naming a
generic function does (types.no-type-arguments). -/
theorem PolyFn.Accepts.instance (hD : D.WellFormed) (hs : s.Fits D scope scope') (hn : scope.BoundsNamed)
    (hP : P.WellFormed D scope) {Γ : Ctx} (hΓ : Γ.NamedIn scope) {fx : Effects} (hfx : fx.row.ParamFree)
    (hr : ∀ T ∈ fx.result.params, T ∈ scope.typeNames) {e : Expr} (h : P.Accepts D scope Γ fx e)
    (hσ : P.InstanceAt D scope' s σs) :
    ∃ τ, HasType D scope' (Γ.substTys s) (fx.substTys s) (e.substTys (P.at s σs)) τ ∧
      Fits τ (P.type.substTys (P.at s σs)) := by
  obtain ⟨-, τ, h, hf⟩ := h
  have := h.substTys hD (hσ.fits hs hn hP) hfx
  rw [PolyFn.at_ctx hP hΓ, show fx.substTys (P.at s σs) = fx.substTys s by
    simp only [Effects.substTys, PolyFn.at_unnamed fun T hT => hP.outer (hr T hT)]] at this
  exact ⟨_, this, hf.substTys _⟩

/-- **A call that gives an argument for a polymorphic function type**, in the calculus: the
function has a parameter for each use `us` of that parameter in its body, of the type of the use,
and the call gives each the argument's instance there (polymorphism.instantiation). -/
theorem PolyFn.Accepts.call (hD : D.WellFormed) (hs : s.Fits D scope scope') (hn : scope.BoundsNamed)
    (hP : P.WellFormed D scope) {Γ : Ctx} (hΓ : Γ.NamedIn scope) {fx : Effects} (hfx : fx.row.ParamFree)
    (hr : ∀ T ∈ fx.result.params, T ∈ scope.typeNames) {e : Expr} (h : P.Accepts D scope Γ fx e)
    {m : Mode} (hm : m ≠ .inout) {args : List Arg} {ps : List (Mode × Ty)}
    (hargs : ArgsFit D scope' (Γ.substTys s) (fx.substTys s) args ps) :
    ∀ {us : List (List Ty)}, (∀ σs ∈ us, P.InstanceAt D scope' s σs) →
      ArgsFit D scope' (Γ.substTys s) (fx.substTys s)
        (us.map (fun σs => .value (e.substTys (P.at s σs))) ++ args)
        (us.map (fun σs => (m, P.type.substTys (P.at s σs))) ++ ps)
  | [], _ => hargs
  | σs :: us, hus => by
    obtain ⟨τ, ht, hf⟩ := h.instance hD hs hn hP hΓ hfx hr (hus σs (.head _))
    exact .value hm ht hf (PolyFn.Accepts.call hD hs hn hP hΓ hfx hr h hm hargs fun σs h => hus σs (.tail _ h))

/-- **The row of every instance is the row as written** (polymorphism.effects-and-escaping): a use
instantiates the parameters and the result alone. So a call through the value is allowed where one
of any function value with that row is.

Missing from polymorphism.effects-and-escaping: the implicit effects of a call through the value,
which the facts count. -/
theorem PolyFn.row_at (P : PolyFn) (θ : TySubst) :
    P.type.substTys θ = .fn (substParamTys θ P.params) (P.result.substTys θ) P.row := rfl

/-! ## The same polymorphic function type -/

/-- **Two polymorphic function types are the same** when they declare as many parameters, with the
same bounds in the same order, and are equal after renaming the parameters in order
(polymorphism.instantiation). -/
structure PolyFn.Same (P Q : PolyFn) : Prop where
  length : P.typeParams.length = Q.typeParams.length
  bounds : P.typeParams.map TypeParam.bounds = Q.typeParams.map TypeParam.bounds
  type : P.type.substTys (P.names.zip (Q.names.map .param)) = Q.type

/-- A value of a type may be passed where the same type is expected (polymorphism.arguments):
each use there, at the types `σs`, is a use of the value at those types. The types here name their
own type parameters alone. -/
theorem PolyFn.Same.instance (h : P.Same Q) (hP : ∀ T ∈ P.type.params, T ∈ P.names) (hd : Q.names.Nodup)
    (hl : σs.length = Q.names.length) : Q.type.substTys (Q.names.zip σs) = P.type.substTys (P.names.zip σs) := by
  have hlen : P.names.length = Q.names.length := by simpa [PolyFn.names] using h.length
  have each : ∀ (ks : List Name) (bs : List Ty), ks.Nodup → bs.length = ks.length →
      (ks.map Ty.param).map (Ty.substTys (ks.zip bs)) = bs := by
    intro ks
    induction ks with
    | nil => intro bs _ hl; rw [List.length_eq_zero_iff.1 hl]; rfl
    | cons k ks ih =>
      intro bs hd hl
      obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      simp only [List.nodup_cons] at hd
      have : (ks.map Ty.param).map (Ty.substTys ((k :: ks).zip (b :: bs))) =
          (ks.map Ty.param).map (Ty.substTys (ks.zip bs)) := by
        simp only [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        have hne : (x == k) = false := beq_eq_false_iff_ne.2 fun e => hd.1 (e ▸ hx)
        simp [Function.comp, Ty.substTys, List.lookup_cons, hne]
      simp only [List.map_cons, this, ih bs hd.2 (by simpa using hl)]
      simp [Ty.substTys]
  rw [← h.type, Ty.substTys_substTys _ _ _ fun T hT =>
    List.lookup_zip_isSome (hP T hT) (by simp [hlen]), TySubst.then_zip, each _ _ hd hl]

/-! ## What is refused -/

/-- **A type that fixes a rigid type is refused** (polymorphism.arguments): what is accepted has a
type that names every type parameter of the polymorphic function type, so an `fn(i64) -> str`, or
a closure literal whose parameter is annotated `i64`, is E0311. -/
theorem PolyFn.names_of_fits {τ : Ty} (hP : P.WellFormed D scope) (hf : Fits τ P.type) (hne : τ ≠ .never) :
    ∀ T ∈ P.names, T ∈ τ.params := by
  intro T hT
  have := hP.used T hT
  cases hf with
  | refl => exact this
  | never => exact absurd rfl hne
  | fn => exact this

/-- **A local is refused** (polymorphism.arguments), one bound to a closure among them: its type
names what is in scope alone, and no rigid type is. -/
theorem PolyFn.local_refused (hP : P.WellFormed D scope) (hp : P.typeParams ≠ []) {Γ : Ctx}
    (hΓ : Γ.NamedIn scope) {x : Name} {τ : Ty} {b : Bool} (hx : Γ.lookup x = some ⟨τ, b⟩) (hne : τ ≠ .never) :
    ¬ Fits τ P.type := fun hf => by
  obtain ⟨p, ps, hps⟩ := List.exists_cons_of_ne_nil hp
  have hT : p.name ∈ P.names := by simp [PolyFn.names, hps]
  exact hP.unshadowed _ hT (hΓ _ (mem_of_lookup hx) _
    (PolyFn.names_of_fits hP hf hne _ hT))

/-- **A rigid type stays in its argument** (polymorphism.arguments): a value of one has no type that
the scope around the argument names. So `|x| x` given for `fn<T>(T) -> A` is E0311, where `A` is the
caller's to infer, whatever `A` is.

Missing from polymorphism.arguments: how a rigid type meets an unknown one, which inference would
find. The types here are the ones that it decides. -/
theorem PolyFn.rigid_stays (hP : P.WellFormed D scope) {T : Name} (hT : T ∈ P.names) {A : Ty}
    (hA : ∀ U ∈ A.params, U ∈ scope.typeNames) : ¬ Fits (.param T) A := fun h => by
  cases h
  exact hP.unshadowed T hT (hA T (by simp [Ty.params]))

theorem name_of_ofName? {B : Name} {t : PreludeTrait} (h : PreludeTrait.ofName? B = some t) : t.name = B := by
  unfold PreludeTrait.ofName? at h
  split at h <;> cases h <;> rfl

/-- What a body knows of a rigid type: it implements a trait exactly when a bound names the
trait. -/
theorem satisfies_param {scope : RowScope} {T B : Name} :
    Satisfies D scope (.param T) B ↔ ∃ p ∈ scope.types, p.name = T ∧ B ∈ p.bounds := by
  constructor
  · intro h
    cases h with
    | param hp hB => exact ⟨_, hp, rfl, hB⟩
    | impl _ hh => cases hh
    | prelude ht hi =>
      obtain ⟨q, hq, hn, hb⟩ := hi.step
      exact ⟨q, hq, hn, name_of_ofName? ht ▸ hb⟩
  · rintro ⟨p, hp, rfl, hB⟩
    exact .param hp hB

/-- **A generic function needs no bound that the rigid types lack** (polymorphism.arguments): where
one is given at a rigid type `T`, each bound of its parameter is one of `T`'s, or the argument is
E0318. -/
theorem PolyFn.bounds_given {Γ : Ctx} {fx : Effects} {f : Name} {types : List Ty} {rows : List Row}
    {τ : Ty} {d : FnDecl} (hd : D.fn? f = some d)
    (h : HasType D (scope.withRigid P) Γ fx (.fnRef f types rows) τ) {q : TypeParam} {T B : Name}
    (hq : (q, .param T) ∈ d.typeParams.zip types) (hB : B ∈ q.bounds) :
    ∃ p ∈ (scope.withRigid P).types, p.name = T ∧ B ∈ p.bounds := by
  cases h with
  | fnRef hd' _ _ _ _ _ hts =>
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    have pair : ∀ {R : TypeParam → Ty → Prop} {ps : List TypeParam} {τs : List Ty}, Forall₂ R ps τs →
        ∀ pa ∈ ps.zip τs, R pa.1 pa.2 := by
      intro R ps τs h
      induction h with
      | nil => intro _ h; cases h
      | cons h _ ih =>
        intro pa hpa
        rcases List.mem_cons.1 hpa with rfl | hpa
        · exact h
        · exact ih pa hpa
    exact satisfies_param.1 ((pair hts _ hq).2.2.1 B hB).1

end Stilt
