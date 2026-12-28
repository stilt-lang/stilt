import Stilt.Instances

/-!
# Fresh types and bound tests in the main calculus

The arm of a `match` on a shape is checked once, with the type of what it reads a rigid type that
has no bound, and runs at every type. `arm_typed`: where the arm's type names no fresh type, as
E0351 asks, its value has one type whatever the fresh type stands for (meta.fresh-types,
meta.leaving-arm). `Stilt.Poly.leaking_has_no_type` shows the need of E0351.

`boundTest_typed`: a branch checked with the bounds of `T: B + …` besides `T`'s own is well-typed at
each type that passes the test, and the other branch, checked without them, at every type
(meta.bound-tests). `comptime if T: B` keeps the branch that the test picks at an instance, so
what it keeps is typed too (meta.static-reflection).
-/

namespace Stilt.Staging

variable {D : Decls}

/-! ## Instantiations that agree -/

mutual

theorem substTys_agree {s s' : TySubst} : ∀ τ : Ty, (∀ T ∈ τ.params, s.lookup T = s'.lookup T) →
    τ.substTys s = τ.substTys s'
  | .int _, _ | .float _, _ | .bool, _ | .str, _ | .unit, _ | .never, _ | .value _, _ => rfl
  | .param T, h => by simp only [Ty.substTys, h T (by simp [Ty.params])]
  | .list τ, h | .set τ, h | .view τ, h | .shared τ, h => by
    simp only [Ty.substTys, substTys_agree τ h]
  | .tuple τs, h | .record _ τs, h | .variant _ τs, h => by
    simp only [Ty.substTys, substTyList_agree τs h]
  | .map κ τ, h => by
    simp only [Ty.substTys, substTys_agree κ fun T hT => h T (by simp [Ty.params, hT]),
      substTys_agree τ fun T hT => h T (by simp [Ty.params, hT])]
  | .fn ps r ρ, h => by
    simp only [Ty.substTys, substParamTys_agree ps fun T hT => h T (by simp [Ty.params, hT]),
      substTys_agree r fun T hT => h T (by simp [Ty.params, hT])]

theorem substTyList_agree {s s' : TySubst} : ∀ τs : List Ty,
    (∀ T ∈ tysParams τs, s.lookup T = s'.lookup T) → substTyList s τs = substTyList s' τs
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [substTyList, substTys_agree τ fun T hT => h T (by simp [tysParams, hT]),
      substTyList_agree τs fun T hT => h T (by simp [tysParams, hT])]

theorem substParamTys_agree {s s' : TySubst} : ∀ ps : List (Mode × Ty),
    (∀ T ∈ paramTysParams ps, s.lookup T = s'.lookup T) → substParamTys s ps = substParamTys s' ps
  | [], _ => rfl
  | (_, τ) :: ps, h => by
    simp only [substParamTys, substTys_agree τ fun T hT => h T (by simp [paramTysParams, hT]),
      substParamTys_agree ps fun T hT => h T (by simp [paramTysParams, hT])]

end

/-- A type that doesn't name `E` has one instance, whatever `E` stands for. -/
theorem substTys_unnamed {E : Name} {σ τ : Ty} (s : TySubst) (h : E ∉ τ.params) :
    τ.substTys ((E, σ) :: s) = τ.substTys s :=
  substTys_agree τ fun T hT => by
    rw [List.lookup_cons, show (T == E) = false from beq_eq_false_iff_ne.2 fun he => h (he ▸ hT)]

theorem ctx_unnamed {E : Name} {σ : Ty} (s : TySubst) : ∀ {Γ : Ctx},
    (∀ xb ∈ Γ, E ∉ xb.2.type.params) → Γ.substTys ((E, σ) :: s) = Γ.substTys s
  | [], _ => rfl
  | xb :: Γ, h => by
    have hb := substTys_unnamed (σ := σ) s (h xb (by simp))
    have := ctx_unnamed (σ := σ) s fun xb hxb => h xb (List.mem_cons_of_mem _ hxb)
    simp only [Ctx.substTys, List.map_cons] at this ⊢
    rw [this]
    simp only [Prod.map, Binding.substTys, hb]

/-! ## The arm of a shape -/

/-- A fresh type: a rigid type parameter without a bound. -/
def fresh (E : Name) : TypeParam := { name := E, bounds := [] }

/-- The scope of an arm that reads a value of the fresh type `E`. -/
def _root_.Stilt.RowScope.withFresh (scope : RowScope) (E : Name) : RowScope :=
  { scope with types := fresh E :: scope.types }

/-- An instance of the scope and any type for the fresh one. No bound is asked of that type. -/
theorem fits_fresh {scope scope' : RowScope} {s : TySubst} (hs : s.Fits D scope scope') {E : Name} {σ : Ty}
    (hE : ∀ p ∈ scope.types, p.name ≠ E ∧ (∀ B as, p.argsOf B = some as → ∀ τ ∈ as, E ∉ τ.params) ∧
      ∀ fT ∈ p.fields, E ∉ fT.2.params)
    (hσ : σ.Ground) (hv : σ.ViewsViewable) (ht : (fresh E).takes scope'.types σ = true) :
    TySubst.Fits D (scope.withFresh E) scope' ((E, σ) :: s) := by
  have old : ∀ p ∈ scope.types, ((E, σ) :: s).lookup p.name = s.lookup p.name := fun p hp => by
    rw [List.lookup_cons, show (p.name == E) = false from beq_eq_false_iff_ne.2 (hE p hp).1]
  refine ⟨?_, ?_, ?_, hs.vars, hs.pairs, hs.passOn, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hσ
    · exact hs.ground p hp
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hv
    · exact hs.viewable p hp
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨σ, by simp [fresh], fun B hB => by cases hB⟩
    · obtain ⟨τ, hl, hb⟩ := hs.covers p hp
      refine ⟨τ, by rw [old p hp, hl], fun B hB => ⟨(hb B hB).1, fun as has => ?_⟩⟩
      rw [List.map_congr_left fun τ hτ => substTys_unnamed (σ := σ) s ((hE p hp).2.1 B as has τ hτ)]
      exact (hb B hB).2 as has
  · intro p hp τ hl fT hfT
    rcases List.mem_cons.1 hp with rfl | hp
    · cases hfT
    · rw [substTys_unnamed s ((hE p hp).2.2 fT hfT)]
      exact hs.records p hp τ (by rw [← old p hp, hl]) fT hfT
  · intro p hp τ hl
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [fresh, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
      exact hl ▸ ht
    · exact hs.args p hp τ (by rw [← old p hp, hl])

/-- **An arm checked once runs at every type** (meta.fresh-types): with `x`, what the arm reads,
of the fresh type `E`, and a type `τ` that doesn't name `E`, as E0351 asks (meta.leaving-arm), the
arm's code has the type `τ` at each type `σ` that the value really has. -/
theorem arm_typed (hD : D.WellFormed) {scope scope' : RowScope} {s : TySubst} (hs : s.Fits D scope scope')
    {E x : Name} {σ τ : Ty} {Γ : Ctx} {fx : Effects} {body : Expr}
    (h : HasType D (scope.withFresh E) (Γ.bind x ⟨.param E, false⟩) fx body τ) (hfx : fx.row.ParamFree)
    (hE : ∀ p ∈ scope.types, p.name ≠ E ∧ (∀ B as, p.argsOf B = some as → ∀ τ ∈ as, E ∉ τ.params) ∧
      ∀ fT ∈ p.fields, E ∉ fT.2.params)
    (hσ : σ.Ground) (hv : σ.ViewsViewable) (ht : (fresh E).takes scope'.types σ = true)
    (hΓ : ∀ xb ∈ Γ, E ∉ xb.2.type.params) (hr : E ∉ fx.result.params) (hτ : E ∉ τ.params) :
    HasType D scope' ((Γ.substTys s).bind x ⟨σ, false⟩) (fx.substTys s) (body.substTys ((E, σ) :: s))
      (τ.substTys s) := by
  have := h.substTys hD (fits_fresh hs hE hσ hv ht) hfx
  rw [substTys_unnamed s hτ] at this
  have hc : (Γ.bind x ⟨.param E, false⟩).substTys ((E, σ) :: s) = (Γ.substTys s).bind x ⟨σ, false⟩ := by
    have hΓ' := ctx_unnamed (σ := σ) s hΓ
    simp only [Ctx.bind, Ctx.substTys, List.map_cons] at hΓ' ⊢
    rw [hΓ']
    simp [Binding.substTys, Ty.substTys]
  have hf : fx.substTys ((E, σ) :: s) = fx.substTys s := by
    simp only [Effects.substTys, substTys_unnamed s hr]
  rwa [hc, hf] at this

/-! ## Bound tests -/

/-- `T` with the bounds of a test besides its own. -/
def bounded (T : Name) (Bs : List Name) (as : List (Name × List Ty)) (p : TypeParam) : TypeParam :=
  if p.name = T then { p with bounds := Bs ++ p.bounds, args := as ++ p.args } else p

/-- The scope of the branch that `T: B + …` guards. -/
def _root_.Stilt.RowScope.withBounds (scope : RowScope) (T : Name) (Bs : List Name)
    (as : List (Name × List Ty)) : RowScope :=
  { scope with types := scope.types.map (bounded T Bs as) }

/-- A bound test at an instance: the type that `T` stands for has an impl of each trait that the
test names, with the bound's arguments, whose own bounds hold (meta.bound-tests). -/
def Passes (D : Decls) (scope' : RowScope) (s : TySubst) (T : Name) (Bs : List Name)
    (as : List (Name × List Ty)) : Prop :=
  ∀ σ, s.lookup T = some σ → ∀ B ∈ Bs, Satisfies D scope' σ B ∧
    ∀ τs, as.lookup B = some τs → TraitArgs D scope' σ B (τs.map (Ty.substTys s))

/-- Bounds with arguments are bounds: no parameter gives arguments for a trait that it doesn't
name. -/
def ArgsNamed (Bs : List Name) (as : List (Name × List Ty)) : Prop :=
  ∀ B τs, as.lookup B = some τs → B ∈ Bs

theorem fits_bounds {scope scope' : RowScope} {s : TySubst} (hs : s.Fits D scope scope') {T : Name}
    {Bs : List Name} {as : List (Name × List Ty)} (hp : Passes D scope' s T Bs as) (hn : ArgsNamed Bs as)
    (hns : ∀ p ∈ scope.types, ArgsNamed p.bounds p.args) : s.Fits D (scope.withBounds T Bs as) scope' := by
  refine ⟨hs.ground, hs.viewable, ?_, hs.vars, hs.pairs, hs.passOn, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨σ, hl, hb⟩ := hs.covers p hmem
    unfold bounded
    split
    · rename_i hT
      refine ⟨σ, hl, fun B hB => ?_⟩
      have test := hp σ (hT ▸ hl) B
      refine ⟨?_, fun τs hτs => ?_⟩
      · rcases List.mem_append.1 hB with hB | hB
        · exact (test hB).1
        · exact (hb B hB).1
      · simp only [TypeParam.argsOf, List.lookup_append] at hτs
        cases ha : as.lookup B with
        | some =>
          rw [ha] at hτs
          cases hτs
          exact (test (hn B _ ha)).2 _ ha
        | none =>
          rw [ha] at hτs
          exact (hb B (hns p hmem B τs hτs)).2 τs hτs
    · exact ⟨σ, hl, hb⟩
  · intro p' hp' σ hl fT hfT
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.1 hp'
    unfold bounded at hl hfT
    split at hl <;> rename_i hT <;> simp only [hT, ite_true, ite_false] at hfT <;>
      exact hs.records p hmem σ hl fT hfT
  · intro p' hp' σ hl
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.1 hp'
    unfold bounded at hl ⊢
    split at hl
    · rename_i hT; rw [ite_eq_left hT]; exact hs.args p hmem σ hl
    · rename_i hT; rw [ite_eq_right hT]; exact hs.args p hmem σ hl

/-- **A bound test picks a well-typed branch at every instance** (meta.bound-tests,
meta.static-reflection): the first, which may use the bounds, where the type passes, and the second
where it doesn't. -/
theorem boundTest_typed (hD : D.WellFormed) {scope scope' : RowScope} {s : TySubst}
    (hs : s.Fits D scope scope') {T : Name} {Bs : List Name} {as : List (Name × List Ty)}
    (hn : ArgsNamed Bs as) (hns : ∀ p ∈ scope.types, ArgsNamed p.bounds p.args) {Γ : Ctx} {fx : Effects}
    {a b : Expr} {τ : Ty} (hfx : fx.row.ParamFree)
    (ha : HasType D (scope.withBounds T Bs as) Γ fx a τ) (hb : HasType D scope Γ fx b τ)
    [Decidable (Passes D scope' s T Bs as)] :
    HasType D scope' (Γ.substTys s) (fx.substTys s)
      ((if Passes D scope' s T Bs as then a else b).substTys s) (τ.substTys s) := by
  split
  · rename_i h; exact ha.substTys hD (fits_bounds hs h hn hns) hfx
  · exact hb.substTys hD hs hfx

end Stilt.Staging
