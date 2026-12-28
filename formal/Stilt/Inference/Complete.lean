import Stilt.Inference.Steps
import Stilt.Inference.Typed

/-!
# Inference loses no typing: the induction

`infer_complete`: whatever types give a body a type, inference keeps them, or stops at an
expression whose type isn't known yet.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {S S' : St} {ρ ρ' : TySubst}

/-- `Γ` names no unknown to come, and is `Γ'` in the instantiation. -/
def CtxIs (S : St) (ρ : TySubst) (Γ Γ' : Ctx) : Prop :=
  (∀ p ∈ Γ, S.store.Within p.2.type) ∧ Γ.substTys ρ = Γ'

/-- `fx` is `fx'` in every instantiation that gives the unknowns so far the same types. -/
def FxIs (S : St) (ρ : TySubst) (fx : TySubst → Effects) (fx' : Effects) : Prop :=
  ∀ ρ', S.store.Agree ρ ρ' → fx ρ' = fx'

/-- The expected type, where there is one, is `τ'`. -/
def HintIs (S : St) (ρ : TySubst) (h : Option Ty) (τ' : Ty) : Prop := ∀ σ, h = some σ → Is S ρ σ τ'

theorem CtxIs.next {Γ Γ' : Ctx} (h : CtxIs S ρ Γ Γ') (hn : Next S ρ S' ρ') : CtxIs S' ρ' Γ Γ' := by
  refine ⟨fun p hp x hx => hn.knows x (h.1 p hp x hx), ?_⟩
  rw [← h.2]
  refine List.map_congr_left fun p hp => ?_
  simp only [Prod.map, Binding.substTys]
  rw [Is.at (S := S) ⟨h.1 p hp, rfl⟩ hn.agree]

theorem FxIs.next {fx : TySubst → Effects} {fx' : Effects} (h : FxIs S ρ fx fx')
    (hn : Next S ρ S' ρ') : FxIs S' ρ' fx fx' :=
  fun ρ'' ha => h ρ'' fun x hx => (ha x (hn.knows x hx)).trans (hn.agree x hx)

theorem HintIs.next {h : Option Ty} {τ' : Ty} (hh : HintIs S ρ h τ') (hn : Next S ρ S' ρ') :
    HintIs S' ρ' h τ' := fun σ hσ => (hh σ hσ).next hn

theorem HintIs.none {τ' : Ty} : HintIs S ρ none τ' := fun _ h => by cases h

theorem HintIs.some {τ τ' : Ty} (h : Is S ρ τ τ') : HintIs S ρ (some τ) τ' := fun _ e => by cases e; exact h

theorem CtxIs.bind {Γ Γ' : Ctx} (h : CtxIs S ρ Γ Γ') (x : Name) (m : Bool) {τ τ' : Ty} (hτ : Is S ρ τ τ') :
    CtxIs S ρ (Γ.bind x ⟨τ, m⟩) (Γ'.bind x ⟨τ', m⟩) := by
  refine ⟨fun p hp => ?_, by rw [substTys_map, h.2, hτ.2]⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hτ.1
  · exact h.1 p hp

theorem CtxIs.lookup {Γ Γ' : Ctx} (h : CtxIs S ρ Γ Γ') {x : Name} {τ' : Ty} {m : Bool}
    (hx : Γ'.lookup x = some ⟨τ', m⟩) : ∃ τ, Γ.lookup x = some ⟨τ, m⟩ ∧ Is S ρ τ τ' := by
  rw [← h.2, Ctx.lookup, Ctx.substTys, lookup_map_snd] at hx
  obtain ⟨⟨τ, m'⟩, hb, he⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨rfl, rfl⟩ := Binding.mk.inj he
  exact ⟨τ, hb, h.1 _ (mem_of_lookup hb), rfl⟩

/-- A type that closed terms may write names no unknown. -/
theorem Is.written (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) {σ : Ty}
    (h : ∀ T ∈ σ.params, T ∈ scope.types.map TypeParam.name) (hs : Sol D S ρ) : Is S ρ σ σ := by
  have hno : ∀ x ∈ σ.params, ∀ n, x ≠ unknown n := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (h x hx); exact hw p hp
  refine ⟨fun x hx => .inr (hno x hx), ?_⟩
  have := Ty.subst_congr (s := ρ) (t := []) σ fun x hx => by
    have : ρ.lookup x = none := hs.covers x fun hx' => by
      obtain ⟨n, _, e⟩ := hs.ok.given x hx'; exact hno x hx n e
    simp [Ty.substTys, this]
  simpa using this

theorem mem_tysParams {x : Name} : ∀ {τs : List Ty}, x ∈ tysParams τs ↔ ∃ τ ∈ τs, x ∈ τ.params
  | [] => by simp [tysParams]
  | τ :: τs => by simp [tysParams, mem_tysParams]

theorem mem_paramTysParams {x : Name} : ∀ {ps : List (Mode × Ty)},
    x ∈ paramTysParams ps ↔ ∃ p ∈ ps, x ∈ p.2.params
  | [] => by simp [paramTysParams]
  | p :: ps => by simp [paramTysParams, mem_paramTysParams]

/-- A declared type at the arguments of a use. -/
theorem Is.zip {names : List Name} {τ : Ty} (hτ : ∀ T ∈ τ.params, T ∈ names) {τs τs' : List Ty}
    (hlen : τs.length = names.length) (h : Are S ρ τs τs') :
    Is S ρ (τ.substTys (names.zip τs)) (τ.substTys (names.zip τs')) := by
  refine ⟨fun x hx => ?_, by rw [Ty.substTys_zip_substTys hτ hlen, h.2]⟩
  obtain ⟨T, hT, hx⟩ := (Ty.mem_params_subst τ).1 hx
  obtain ⟨σ, hl⟩ := Option.isSome_iff_exists.1 (List.lookup_zip_isSome (hτ T hT) hlen)
  exact h.1 σ (List.of_mem_zip (mem_of_lookup hl)).2 x (by simpa [Ty.substTys, hl] using hx)

theorem Are.length {τs τs' : List Ty} (h : Are S ρ τs τs') : τs.length = τs'.length := by
  rw [← h.2, List.length_map]

/-- A type that is known to be a list, by its constructor. -/
theorem Is.list {σ τ' : Ty} (h : Is S ρ σ (.list τ') ∧ (Ty.list τ').shape = σ.shape) :
    ∃ τ, σ = .list τ ∧ Is S ρ τ τ' := by
  obtain ⟨h, hs⟩ := h
  cases σ <;> simp only [Ty.shape, reduceCtorEq] at hs
  exact ⟨_, rfl, h.1, Ty.list.inj h.2⟩

theorem Is.tuple {σ : Ty} {τs' : List Ty} (h : Is S ρ σ (.tuple τs') ∧ (Ty.tuple τs').shape = σ.shape) :
    ∃ τs, σ = .tuple τs ∧ Are S ρ τs τs' := by
  obtain ⟨h, hs⟩ := h
  cases σ <;> simp only [Ty.shape, reduceCtorEq] at hs
  refine ⟨_, rfl, fun τ hτ x hx => h.1 x (mem_tysParams.2 ⟨τ, hτ, hx⟩), ?_⟩
  have := h.2; rw [Ty.substTys, substTyList_eq_map] at this; exact Ty.tuple.inj this

theorem Is.record {σ : Ty} {R : Name} {τs' : List Ty}
    (h : Is S ρ σ (.record R τs') ∧ (Ty.record R τs').shape = σ.shape) :
    ∃ τs, σ = .record R τs ∧ Are S ρ τs τs' := by
  obtain ⟨h, hs⟩ := h
  cases σ <;> simp only [Ty.shape, reduceCtorEq, Ty.record.injEq] at hs
  obtain ⟨rfl, -⟩ := hs
  refine ⟨_, rfl, fun τ hτ x hx => h.1 x (mem_tysParams.2 ⟨τ, hτ, hx⟩), ?_⟩
  have := h.2; rw [Ty.substTys, substTyList_eq_map] at this; exact (Ty.record.inj this).2

/-- A type that may still be open but isn't, when it is a function's. -/
theorem Is.fn {ps : List (Mode × Ty)} {r r' : Ty} {row row' : Row} {τs' : List Ty}
    (h : Is S ρ (.fn ps r row') (.fn (τs'.map (.let, ·)) r' row)) :
    row' = row ∧ Is S ρ r r' ∧ Are S ρ (ps.map Prod.snd) τs' ∧ ∀ p ∈ ps, p.1 = .let := by
  have he := h.2
  rw [Ty.substTys, substParamTys_eq_map] at he
  obtain ⟨h₁, h₂, h₃⟩ := Ty.fn.inj he
  refine ⟨h₃, ⟨fun x hx => h.1 x (by simp [Ty.params, hx]), h₂⟩, ⟨fun τ hτ x hx => h.1 x ?_, ?_⟩, fun p hp => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
    simp only [Ty.params, List.mem_append]
    exact .inl (mem_paramTysParams.2 ⟨p, hp, hx⟩)
  · simpa [Function.comp_def] using congrArg (List.map Prod.snd) h₁
  · have : (p.1, p.2.substTys ρ) ∈ τs'.map (Mode.let, ·) := h₁ ▸ List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨_, -, he⟩ := List.mem_map.1 this
    exact (Prod.mk.inj he).1.symm

theorem Is.mkFn {τs τs' : List Ty} {r r' : Ty} {row : Row} (hs : Are S ρ τs τs') (hr : Is S ρ r r') :
    Is S ρ (.fn (τs.map (.let, ·)) r row) (.fn (τs'.map (.let, ·)) r' row) := by
  refine ⟨fun x hx => ?_, by rw [Ty.substTys, substParamTys_eq_map, ← hs.2, hr.2]; simp [Function.comp_def]⟩
  simp only [Ty.params, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨p, hp, hx⟩ := mem_paramTysParams.1 hx
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hp
    exact hs.1 τ hτ x hx
  · exact hr.1 x hx

theorem Is.mkTuple {τs τs' : List Ty} (h : Are S ρ τs τs') : Is S ρ (.tuple τs) (.tuple τs') :=
  ⟨fun x hx => by obtain ⟨τ, hτ, hx⟩ := mem_tysParams.1 hx; exact h.1 τ hτ x hx,
    by rw [Ty.substTys, substTyList_eq_map, h.2]⟩

theorem Is.mkVariant {T : Name} {τs τs' : List Ty} (h : Are S ρ τs τs') :
    Is S ρ (.variant T τs) (.variant T τs') :=
  ⟨fun x hx => by obtain ⟨τ, hτ, hx⟩ := mem_tysParams.1 hx; exact h.1 τ hτ x hx,
    by rw [Ty.substTys, substTyList_eq_map, h.2]⟩

theorem Is.mkList {τ τ' : Ty} (h : Is S ρ τ τ') : Is S ρ (.list τ) (.list τ') :=
  ⟨h.1, by rw [Ty.substTys, h.2]⟩

theorem Is.const {τ : Ty} (h : τ.params = []) (hρ : τ.substTys ρ = τ := by rfl) : Is S ρ τ τ :=
  ⟨fun x hx => absurd (h ▸ hx) (by simp), hρ⟩

theorem Complete.callee (hs : Sol D S ρ) (t : Term) {row : Row} {τ r' : Ty} {τs' : List Ty}
    (h : Is S ρ τ (.fn (τs'.map (.let, ·)) r' row)) :
    Complete D (callee t τs'.length row τ) S ρ fun S' ρ' a =>
      a.2.2 = row ∧ Is S' ρ' a.2.1 r' ∧ Are S' ρ' (a.1.map Prod.snd) τs' := by
  refine bind (resolve hs h) fun σ S₁ ρ₁ hs₁ _ hσ => ?_
  refine bind (kindOf hs₁ σ) fun k S₂ ρ₂ hs₂ _ hk => ?_
  obtain ⟨rfl, rfl, rfl⟩ := hk
  obtain ⟨hσ, hf⟩ := hσ
  split
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hσ.fn
    rw [ite_eq_left ⟨by have := h₃.length; simpa using this, h₄⟩]
    exact pure hs₂ ⟨h₁, h₂, h₃⟩
  · rename_i x _
    refine bind (originOf hs₂ x) fun o S₃ ρ₃ hs₃ hn₃ _ => ?_
    refine bind (freshes o τs' hs₃) fun τs S₄ ρ₄ hs₄ hn₄ hτs => ?_
    refine bind (fresh hs₄ o (k := .any) (τ' := r') rfl) fun r S₅ ρ₅ hs₅ hn₅ hr => ?_
    refine bind (same hs₅ t (((hσ.next hn₃).next hn₄).next hn₅) (.mkFn (hτs.next hn₅) hr)) fun _ S₆ ρ₆ hs₆ hn₆ _ => ?_
    exact pure hs₆ ⟨rfl, hr.next hn₆, by simpa [Function.comp_def] using (hτs.next hn₅).next hn₆⟩
  · rename_i σ _ _ hne₁ hne₂
    exfalso
    cases ho : S₂.store.openAt σ with
    | some q =>
      obtain ⟨x, k⟩ := q
      obtain ⟨rfl, hx⟩ := openAt_some ho
      have hk := hs₂.sat.kinds (x, k) hx
      rw [hσ.2] at hk
      cases k <;> simp only [Kind.takes, reduceCtorEq] at hk
      exact hne₂ x rfl (by simp [ho])
    | none =>
      have hsh := shape_subst hs₂.covers hf ho
      rw [hσ.2] at hsh
      cases σ <;> simp only [Ty.shape, reduceCtorEq] at hsh
      exact hne₁ _ _ _ rfl

/-- The hints for expressions in a row, as far as they go. -/
def HintsAre (S : St) (ρ : TySubst) (hs τs' : List Ty) : Prop :=
  hs = [] ∨ Are S ρ hs τs'

theorem HintsAre.head {hs : List Ty} {τ' : Ty} {τs' : List Ty} (h : HintsAre S ρ hs (τ' :: τs')) :
    HintIs S ρ hs.head? τ' := by
  rcases h with rfl | h
  · exact .none
  · cases hs with
    | nil => exact .none
    | cons τ hs => exact .some h.head

theorem HintsAre.tail {hs : List Ty} {τ' : Ty} {τs' : List Ty} (h : HintsAre S ρ hs (τ' :: τs')) :
    HintsAre S ρ hs.tail τs' := by
  rcases h with rfl | h
  · exact .inl rfl
  · cases hs with
    | nil => exact .inl rfl
    | cons τ hs => exact .inr h.tail

theorem HintsAre.next {hs τs' : List Ty} (h : HintsAre S ρ hs τs') (hn : Next S ρ S' ρ') :
    HintsAre S' ρ' hs τs' := h.imp id fun h => h.next hn

theorem closureParams_ctx {Γ : Ctx} : ∀ {Δ : Ctx} {ps : List Param}, (∀ p ∈ Δ, S.store.Within p.2.type) →
    (∀ p ∈ ps, S.store.Within p.type) → ∀ p ∈ Δ.params ps, S.store.Within p.2.type
  | _, [], h, _ => h
  | _, q :: ps, h, h' => closureParams_ctx (Γ := Γ) (ps := ps) (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h' q (.head _)
      · exact h p hp) fun p hp => h' p (.tail _ hp)

theorem closureParams_type : ∀ {ps : List (Name × Option Ty)} {τs : List Ty},
    ∀ p ∈ closureParams ps τs, p.type ∈ τs
  | [], _, _, h => by simp [closureParams] at h
  | _ :: _, [], _, h => by simp [closureParams] at h
  | _ :: ps, τ :: τs, p, h => by
    simp only [closureParams, List.map_cons, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (closureParams_type (ps := ps) p h)

theorem closureParams_subst (ρ : TySubst) : ∀ (ps : List (Name × Option Ty)) (τs : List Ty),
    (closureParams ps τs).map (Param.substTys ρ) = closureParams ps (τs.map (Ty.substTys ρ))
  | [], _ => by simp [closureParams]
  | _ :: _, [] => by simp [closureParams]
  | _ :: ps, τ :: τs => by
    have := closureParams_subst ρ ps τs
    simp only [closureParams] at this
    simp [closureParams, Param.substTys, this]

theorem closureParams_let : ∀ {ps : List (Name × Option Ty)} {τs : List Ty}, τs.length = ps.length →
    (closureParams ps τs).map Param.sig = τs.map (.let, ·)
  | [], [], _ => rfl
  | _ :: ps, τ :: τs, h => by
    have := closureParams_let (ps := ps) (τs := τs) (by simpa using h)
    simp only [closureParams] at this
    simp [closureParams, Param.sig, this]

theorem Annotated.length_eq : ∀ {ps : List (Name × Option Ty)} {τs : List Ty}, Annotated ps τs →
    τs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ h.2.length_eq

/-- The parameters of a closure, in scope in its body. -/
theorem CtxIs.closure {Γ Γ' : Ctx} (h : CtxIs S ρ Γ Γ') (ps : List (Name × Option Ty)) {τs τs' : List Ty}
    (hτ : Are S ρ τs τs') :
    CtxIs S ρ (Γ.freeze.params (closureParams ps τs)) (Γ'.freeze.params (closureParams ps τs')) := by
  refine ⟨closureParams_ctx (Γ := Γ) ?_ fun p hp => hτ.1 _ (closureParams_type p hp), ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq
  · rw [Ctx.params_substTys, Ctx.freeze_substTys, h.2, closureParams_subst, hτ.2]

end Stilt.Inference
