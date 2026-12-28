import Stilt.Inference.CompleteCases
import Stilt.Inference.PatternTypes

/-!
# Inference loses no typing: patterns, fields and arms

`Complete.binds`: whatever type makes a pattern fit what it matches, inference takes the pattern, and
gives its names the types of which those are instances.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {S S' : St} {ρ ρ' : TySubst}

theorem Is.variant {σ : Ty} {T : Name} {τs' : List Ty}
    (h : Is S ρ σ (.variant T τs') ∧ (Ty.variant T τs').outer = σ.outer) :
    ∃ τs, σ = .variant T τs ∧ Are S ρ τs τs' := by
  obtain ⟨h, hs⟩ := h
  cases σ <;> simp only [Ty.outer, reduceCtorEq, Ty.variant.injEq] at hs
  obtain ⟨rfl, -⟩ := hs
  refine ⟨_, rfl, fun τ hτ x hx => h.1 x (mem_tysParams.2 ⟨τ, hτ, hx⟩), ?_⟩
  have := h.2; rw [Ty.substTys, substTyList_eq_map] at this; exact (Ty.variant.inj this).2

/-- A type that a frame's becomes in the instantiation, and that is known by its constructor, is one
of the frame. -/
theorem Frame.parts_is {F : Frame} {σ : Ty} {τs' : List Ty} (h : Is S ρ σ (F.make τs'))
    (hs : (F.make τs').outer = σ.outer) (hl : τs'.length = F.arity) :
    ∃ τs, F.parts? σ = some τs ∧ Are S ρ τs τs' := by
  cases F with
  | tuple n =>
    obtain ⟨τs, rfl, hτ⟩ := Is.tuple ⟨h, hs⟩
    exact ⟨τs, ite_eq_left (hτ.length.trans hl), hτ⟩
  | record R n =>
    obtain ⟨τs, rfl, hτ⟩ := Is.record ⟨h, hs⟩
    exact ⟨τs, ite_eq_left ⟨rfl, hτ.length.trans hl⟩, hτ⟩
  | variant V n =>
    obtain ⟨τs, rfl, hτ⟩ := Is.variant ⟨h, hs⟩
    exact ⟨τs, ite_eq_left ⟨rfl, hτ.length.trans hl⟩, hτ⟩
  | list =>
    match τs', hl with
    | [τ'], _ =>
      obtain ⟨τ, rfl, hτ⟩ := Is.list ⟨h, hs⟩
      exact ⟨[τ], rfl, .cons hτ ⟨by simp, rfl⟩⟩

theorem Are.replicate {τ τ' : Ty} (h : Is S ρ τ τ') (n : Nat) :
    Are S ρ (List.replicate n τ) (List.replicate n τ') :=
  ⟨fun σ hσ => (List.mem_replicate.1 hσ).2 ▸ h.1, by simp [h.2]⟩

theorem Frame.make_is {F : Frame} {τs τs' : List Ty} (h : Are S ρ τs τs') (hl : τs'.length = F.arity) :
    Is S ρ (F.make τs) (F.make τs') := by
  cases F with
  | tuple n => exact .mkTuple h
  | record R n =>
    exact ⟨fun x hx => by obtain ⟨τ, hτ, hx⟩ := mem_tysParams.1 hx; exact h.1 τ hτ x hx,
      by rw [Frame.make, Ty.substTys, substTyList_eq_map, h.2]; rfl⟩
  | variant V n => exact .mkVariant h
  | list =>
    match τs, τs', hl, h with
    | [τ], [τ'], _, h => exact .mkList h.head
    | [], [_], _, h => have := h.2; simp at this
    | _ :: _ :: _, [_], _, h => have := h.2; simp at this

namespace Complete

theorem «open» (F : Frame) (t : Term) {τ : Ty} {τs' : List Ty} (hs : Sol D S ρ) (h : Is S ρ τ (F.make τs'))
    (hl : τs'.length = F.arity) : Complete D (F.open t τ) S ρ fun S' ρ' τs => Are S' ρ' τs τs' := by
  refine bind (resolve hs h) fun σ S₁ ρ₁ hs₁ _ hσ => ?_
  obtain ⟨hσ, hf⟩ := hσ
  split
  · rename_i τs hp
    refine pure hs₁ ?_
    have ho : (F.make τs').outer = σ.outer := by
      obtain ⟨rfl, hl'⟩ := Frame.parts?_make hp
      have hlen : τs.length = τs'.length := hl'.trans hl.symm
      cases F <;> simp [Frame.make, Ty.outer, List.map_const', hlen]
    obtain ⟨τs₁, hp', ha⟩ := Frame.parts_is hσ ho hl
    rw [hp] at hp'; cases hp'; exact ha
  · rename_i hp
    refine bind (kindOf hs₁ σ) fun k S₂ ρ₂ hs₂ _ hk => ?_
    obtain ⟨rfl, rfl, rfl⟩ := hk
    split
    · rename_i x _
      refine bind (originOf hs₂ x) fun o S₃ ρ₃ hs₃ hn₃ _ => ?_
      rw [← hl]
      refine bind (freshes o τs' hs₃) fun τs S₄ ρ₄ hs₄ hn₄ hτs => ?_
      refine bind (same hs₄ t ((hσ.next hn₃).next hn₄) (Frame.make_is hτs hl)) fun _ S₅ ρ₅ hs₅ hn₅ _ => ?_
      exact pure hs₅ (hτs.next hn₅)
    · rename_i σ _ _ hne
      exfalso
      cases ho : S₂.store.openAt σ with
      | some q =>
        obtain ⟨x, k⟩ := q
        obtain ⟨rfl, hx⟩ := openAt_some ho
        have hk := hs₂.sat.kinds (x, k) hx
        rw [hσ.2] at hk
        cases k with
        | any => exact hne x rfl (by simp [ho])
        | _ => cases F <;> simp [Frame.make, Kind.takes] at hk
      | none =>
        have hsh := outer_subst hs₂.covers hf ho
        rw [hσ.2] at hsh
        obtain ⟨_, hp', _⟩ := Frame.parts_is hσ hsh hl
        rw [hp] at hp'; cases hp'

theorem pairs (t : Term) : ∀ {S : St} {ρ : TySubst} {τs σs L : List Ty}, Sol D S ρ → Are S ρ τs L →
    Are S ρ σs L → Complete D (pairs t τs σs) S ρ fun _ _ _ => True
  | _, _, [], [], _, hs, _, _ => by unfold Inference.pairs; exact pure hs trivial
  | _, _, [], _ :: _, _, _, h, h' | _, _, _ :: _, [], _, _, h, h' => by
    have := h.length.trans h'.length.symm; simp at this
  | _, _, τ :: τs, σ :: σs, [], hs, h, _ => by have := h.2; simp at this
  | _, _, τ :: τs, σ :: σs, _ :: _, hs, h, h' => by
    unfold Inference.pairs
    exact bind (same hs t h.head h'.head) fun _ _ _ hs₁ hn _ => pairs t hs₁ (h.tail.next hn) (h'.tail.next hn)

theorem exact (t : Term) {τ δ : Ty} (hs : Sol D S ρ) (h : Is S ρ τ δ) (hδ : Is S ρ δ δ) :
    Complete D (do Inference.same t τ δ; Pure.pure ([] : List Ty)) S ρ fun S' ρ' σs => Are S' ρ' σs [] :=
  bind (same hs t h hδ) fun _ _ _ hs₁ _ _ => pure hs₁ ⟨by simp, rfl⟩

end Complete

theorem RecordDecl.fields_is (hD : D.WellFormed) {R : Name} {r : RecordDecl} (hR : D.record? R = some r)
    {τs τs' : List Ty} (hτ : Are S ρ τs τs') (hl : τs'.length = r.typeParams.length) {f : Name} {τ' : Ty}
    (h : (r.fieldsAt τs').lookup f = some τ') : ∃ τ, (r.fieldsAt τs).lookup f = some τ ∧ Is S ρ τ τ' := by
  rw [RecordDecl.lookup_fieldsAt] at h ⊢
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, by rw [hφ]; rfl, .zip (hD.paramsDeclared.fields r (List.mem_of_find?_eq_some hR) _ (mem_of_lookup hφ))
    (by rw [hτ.length, hl]) hτ⟩

theorem VariantDecl.payload_is (hD : D.WellFormed) {T C : Name} {v : VariantDecl} (hT : D.variant? T = some v)
    {τs τs' σs' : List Ty} (hτ : Are S ρ τs τs') (hl : τs'.length = v.typeParams.length)
    (h : (v.ctorsAt τs').lookup C = some σs') : ∃ σs, (v.ctorsAt τs).lookup C = some σs ∧ Are S ρ σs σs' := by
  rw [VariantDecl.lookup_ctorsAt] at h ⊢
  obtain ⟨φs, hφ, rfl⟩ := Option.map_eq_some_iff.1 h
  have hdecl := hD.paramsDeclared.payloads v (List.mem_of_find?_eq_some hT) _ (mem_of_lookup hφ)
  have hz : ∀ φ ∈ φs, Is S ρ (φ.substTys (v.typeArgs τs)) (φ.substTys (v.typeArgs τs')) := fun φ hφ =>
    .zip (hdecl φ hφ) (by rw [hτ.length, hl]) hτ
  refine ⟨_, by rw [hφ]; rfl, fun σ hσ => ?_, ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hσ; exact (hz φ hφ).1
  · rw [List.map_map]; exact List.map_congr_left fun φ hφ => (hz φ hφ).2

theorem fieldTypes_is {declared declared' : List (Name × Ty)}
    (hd : ∀ f τ', declared'.lookup f = some τ' → ∃ τ, declared.lookup f = some τ ∧ Is S ρ τ τ') :
    ∀ {fs : List Name} {σs' : List Ty}, fieldTypes declared' fs = some σs' →
      ∃ σs, fieldTypes declared fs = some σs ∧ Are S ρ σs σs'
  | [], _, h => by cases h; exact ⟨[], rfl, by simp, rfl⟩
  | f :: fs, _, h => by
    unfold fieldTypes at h
    split at h
    · rename_i τ' τs' hl hs
      cases h
      obtain ⟨τ, hτ, hi⟩ := hd f τ' hl
      obtain ⟨σs, hσ, ha⟩ := fieldTypes_is hd hs
      exact ⟨τ :: σs, by simp only [fieldTypes, hτ, hσ], .cons hi ha⟩
    · cases h

mutual

/-- **A pattern loses no typing** (patterns.pattern-types): where it fits a type of which that of
what it matches is one, inference gives the names that it binds the types that they have there. -/
theorem Complete.binds (hD : D.WellFormed) (t : Term) (p₀ : Nat) : ∀ {p : Pattern} {S : St} {ρ : TySubst}
    {τ τ' : Ty} {σs' : List Ty}, PatFits D p τ' σs' → p.hasConst = false → Sol D S ρ → Is S ρ τ τ' →
      Complete D (Inference.binds (sigs D) t p₀ τ p) S ρ fun S' ρ' σs => Are S' ρ' σs σs'
  | _, _, _, _, _, _, .wild, _, hs, _ => by unfold Inference.binds; exact .pure hs ⟨by simp, rfl⟩
  | _, _, _, _, _, _, .bind, _, hs, h => by
    unfold Inference.binds; exact .pure hs (.cons h ⟨by simp, rfl⟩)
  | _, _, _, _, _, _, .int (k := k) hn, _, hs, h => by
    unfold Inference.binds
    refine .bind (.fresh hs p₀ (k := .int) (τ' := .int k) rfl) fun σ S₁ ρ₁ hs₁ hn₁ hσ => ?_
    refine .bind (.same hs₁ t (h.next hn₁) hσ) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
    refine .bind (.later hs₂ fun ρ' ha => ⟨k, (hσ.next hn₂).at ha, hn⟩) fun _ _ _ hs₃ _ _ => .pure hs₃ ⟨by simp, rfl⟩
  | _, _, _, _, _, _, .bool, _, hs, h => by unfold Inference.binds; exact .exact t hs h (.const rfl)
  | _, _, _, _, _, _, .str, _, hs, h => by unfold Inference.binds; exact .exact t hs h (.const rfl)
  | _, _, _, _, _, _, .unit, _, hs, h => by unfold Inference.binds; exact .exact t hs h (.const rfl)
  | _, _, _, _, _, _, .tuple hf, hc, hs, h => by
    unfold Inference.binds
    exact .bind (.open (.tuple _) t hs h hf.types_length.symm) fun _ _ _ hs₁ _ hτ => Complete.bindsAll hD t p₀ hf hc hs₁ hτ
  | _, _, _, _, _, _, .record hR ha hnd hf, hc, hs, h => by
    unfold Inference.binds
    have hsig : (sigs D).record _ = some _ := hR
    simp only [hsig, hnd, ↓reduceIte]
    refine .bind (.open (.record _ _) t hs h ha) fun _ _ _ hs₁ _ hτ => ?_
    exact Complete.bindsFields hD t p₀ hf hc hs₁ fun S ρ hn f τ' hl => RecordDecl.fields_is hD hR (hτ.next hn) ha hl
  | _, _, _, _, _, _, .variant hT ha hC hf, hc, hs, h => by
    unfold Inference.binds
    have hsig : (sigs D).variant _ = some _ := hT
    simp only [hsig]
    refine .bind (.open (.variant _ _) t hs h ha) fun _ _ _ hs₁ _ hτ => ?_
    obtain ⟨σs, hσ, hσs⟩ := VariantDecl.payload_is hD hT hτ ha hC
    rw [hσ]
    exact Complete.bindsAll hD t p₀ hf hc hs₁ hσs
  | _, _, _, _, _, _, .or hp hq hb, hc, hs, h => by
    unfold Inference.binds
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at hc
    simp only [hb, ↓reduceIte]
    refine .bind (Complete.binds hD t p₀ hp hc.1 hs h) fun σs S₁ ρ₁ hs₁ hn₁ h₁ => ?_
    refine .bind (Complete.binds hD t p₀ hq hc.2 hs₁ (h.next hn₁)) fun σs' S₂ ρ₂ hs₂ hn₂ h₂ => ?_
    exact .bind (.pairs t hs₂ (h₁.next hn₂) h₂) fun _ _ _ hs₃ hn₃ _ => .pure hs₃ ((h₁.next hn₂).next hn₃)
  | _, _, _, _, _, _, .list (τ := τ') (r := r) hf, hc, hs, h => by
    unfold Inference.binds
    refine .bind (.open .list t (τs' := [τ']) hs h rfl) fun τs S₁ ρ₁ hs₁ _ hτ => ?_
    match τs, hτ with
    | [], hτ => have := hτ.2; simp at this
    | τ :: _, hτ =>
      refine .bind (Complete.bindsAll hD t p₀ hf hc hs₁ (.replicate hτ.head _)) fun σs S₂ ρ₂ hs₂ hn₂ h₂ => ?_
      refine .pure hs₂ (h₂.append ?_)
      have hi := Is.mkList (hτ.head.next hn₂)
      exact ⟨fun σ hσ => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hσ; exact hi.1, by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => hi.2⟩
  | _, _, _, _, _, _, .const .., hc, _, _ => by simp [Pattern.hasConst] at hc

theorem Complete.bindsAll (hD : D.WellFormed) (t : Term) (p₀ : Nat) : ∀ {ps : List Pattern} {S : St} {ρ : TySubst}
    {τs τs' σs' : List Ty}, PatsFit D ps τs' σs' → patternsHaveConst ps = false → Sol D S ρ → Are S ρ τs τs' →
      Complete D (Inference.bindsAll (sigs D) t p₀ τs ps) S ρ fun S' ρ' σs => Are S' ρ' σs σs'
  | _, _, _, [], _, _, .nil, _, hs, _ => by unfold Inference.bindsAll; exact .pure hs ⟨by simp, rfl⟩
  | _, _, _, _ :: _, _, _, .nil, _, _, h => by have := h.2; simp at this
  | _, _, _, [], _, _, .cons .., _, _, h => by have := h.2; simp at this
  | _, _, _, τ :: τs, _, _, .cons hp hps, hc, hs, h => by
    unfold Inference.bindsAll
    simp only [patternsHaveConst, Bool.or_eq_false_iff] at hc
    refine .bind (Complete.binds hD t p₀ hp hc.1 hs h.head) fun σs S₁ ρ₁ hs₁ hn₁ h₁ => ?_
    exact .bind (Complete.bindsAll hD t p₀ hps hc.2 hs₁ (h.tail.next hn₁)) fun _ _ _ hs₂ hn₂ h₂ =>
      .pure hs₂ ((h₁.next hn₂).append h₂)

theorem Complete.bindsFields (hD : D.WellFormed) (t : Term) (p₀ : Nat) : ∀ {fs : List (Name × Pattern)} {S : St}
    {ρ : TySubst} {declared declared' : List (Name × Ty)} {σs' : List Ty}, FieldPatsFit D declared' fs σs' →
      fieldPatternsHaveConst fs = false → Sol D S ρ →
      (∀ S' ρ', Next S ρ S' ρ' → ∀ f τ', declared'.lookup f = some τ' →
        ∃ τ, declared.lookup f = some τ ∧ Is S' ρ' τ τ') →
      Complete D (Inference.bindsFields (sigs D) t p₀ declared fs) S ρ fun S' ρ' σs => Are S' ρ' σs σs'
  | _, _, _, _, _, _, .nil, _, hs, _ => by unfold Inference.bindsFields; exact .pure hs ⟨by simp, rfl⟩
  | _, S, ρ, _, _, _, .cons hl hp hps, hc, hs, h => by
    unfold Inference.bindsFields
    simp only [fieldPatternsHaveConst, Bool.or_eq_false_iff] at hc
    obtain ⟨τ, hτ, hi⟩ := h S ρ ⟨fun _ h => h, fun _ _ => rfl⟩ _ _ hl
    simp only [hτ]
    refine .bind (Complete.binds hD t p₀ hp hc.1 hs hi) fun σs S₁ ρ₁ hs₁ hn₁ h₁ => ?_
    exact .bind (Complete.bindsFields hD t p₀ hps hc.2 hs₁ fun S' ρ' hn => h S' ρ' (hn₁.trans hn))
      fun _ _ _ hs₂ hn₂ h₂ => .pure hs₂ ((h₁.next hn₂).append h₂)

end

/-! ## Arms -/

/-- The names of a pattern, in scope in its arm. -/
theorem CtxIs.bindAll {Γ Γ' : Ctx} (h : CtxIs S ρ Γ Γ') (xs : List Name) {σs σs' : List Ty} (hσ : Are S ρ σs σs') :
    CtxIs S ρ (Γ.bindAll xs σs) (Γ'.bindAll xs σs') := by
  refine ⟨?_, by rw [Ctx.bindAll_substTys_map, h.2, hσ.2]⟩
  have : ∀ (l : List (Name × Ty)) {Δ : Ctx}, (∀ p ∈ Δ, S.store.Within p.2.type) → (∀ p ∈ l, S.store.Within p.2) →
      ∀ p ∈ l.foldl (fun Γ (x, τ) => Ctx.bind Γ x ⟨τ, false⟩) Δ, S.store.Within p.2.type := by
    intro l
    induction l with
    | nil => intro Δ h _; exact h
    | cons q l ih =>
      intro Δ h h'
      refine ih (fun p hp => ?_) fun p hp => h' p (.tail _ hp)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h' q (.head _)
      · exact h p hp
  exact this _ h.1 fun p hp => hσ.1 _ (List.of_mem_zip hp).2

/-- The type that the arms after one are checked against, which stays without one only while every
arm has the type `Never`. -/
theorem Complete.arm_common {h : Option Ty} {τ τ' : Ty} (hs : Sol D S ρ) (hh : HintIs S ρ h τ') (hτ : Is S ρ τ τ') :
    Complete D (Inference.common h τ) S ρ fun S' ρ' h' => HintIs S' ρ' h' τ' ∧ (h' = none → τ' = .never) := by
  cases h with
  | some σ => exact .pure hs ⟨hh, fun h => by cases h⟩
  | none =>
    refine .bind (.resolve hs hτ) fun σ S₁ ρ₁ hs₁ hn hσ => ?_
    split
    · rename_i e; exact .pure hs₁ ⟨.none, fun _ => by rw [← hσ.1.2, e]; rfl⟩
    · exact .pure hs₁ ⟨.some (hτ.next hn), fun h => by cases h⟩

end Stilt.Inference
