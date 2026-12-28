import Stilt.Inference.Complete

/-!
# Inference gives the most general answer

`infer_complete`, by induction on the body, and what it says of a body that inference starts:
every typing of the body is an instance of what inference gives.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope}

/-- Shows a closed type at its instance. -/
macro "is_const" : tactic => `(tactic| exact Is.const rfl)

theorem parts_list {S : St} {ρ : TySubst} {hs : List Ty} {τ' : Ty}
    (h : hs = [] ∨ ∃ σ, Is S ρ σ (.list τ') ∧ (match σ with | .list τ => some [τ] | _ => none) = some hs) :
    HintIs S ρ hs.head? τ' := by
  rcases h with rfl | ⟨σ, hσ, h⟩
  · exact .none
  · split at h
    · cases h; exact .some ⟨hσ.1, Ty.list.inj hσ.2⟩
    · cases h

theorem parts_tuple {S : St} {ρ : TySubst} {hs τs' : List Ty} {n : Nat}
    (h : hs = [] ∨ ∃ σ, Is S ρ σ (.tuple τs') ∧ elems n σ = some hs) : HintsAre S ρ hs τs' := by
  rcases h with rfl | ⟨σ, hσ, h⟩
  · exact .inl rfl
  · unfold elems at h
    split at h
    · split at h <;> cases h
      refine .inr ⟨fun τ hτ x hx => hσ.1 x (mem_tysParams.2 ⟨τ, hτ, hx⟩), ?_⟩
      have := hσ.2; rw [Ty.substTys, substTyList_eq_map] at this; exact Ty.tuple.inj this
    · cases h

theorem parts_fn {S : St} {ρ : TySubst} {hs τs' : List Ty} {r' : Ty} {row : Row} {n : Nat}
    (h : hs = [] ∨ ∃ σ, Is S ρ σ (.fn (τs'.map (.let, ·)) r' row) ∧ signature n σ = some hs) :
    hs = [] ∨ Are S ρ hs (τs' ++ [r']) := by
  rcases h with rfl | ⟨σ, hσ, h⟩
  · exact .inl rfl
  · unfold signature at h
    split at h
    · split at h <;> cases h
      obtain ⟨-, h₂, h₃, -⟩ := hσ.fn
      exact .inr (h₃.append (.cons h₂ ⟨by simp, rfl⟩))
    · cases h

theorem HintsAre.of_replicate {S : St} {ρ : TySubst} {τ τ' : Ty} (h : Is S ρ τ τ') (n : Nat) :
    HintsAre S ρ (List.replicate n τ) (List.replicate n τ') :=
  .inr ⟨fun σ hσ => (List.mem_replicate.1 hσ).2 ▸ h.1, by simp [h.2]⟩

theorem result_is {S : St} {ρ : TySubst} (o : BinOp) {τ τ' : Ty} (h : Is S ρ τ τ') :
    Is S ρ (o.result τ) (o.result τ') := by
  cases o
  · exact h
  · exact .const rfl

mutual

/-- Whatever types give an expression a type, inference keeps them: it gives the expression a type
of which that one is an instance, with an instantiation that extends the one before, or it stops
at an expression whose type must be known and isn't yet (types.known-types). It never answers a
mismatch, or any other error, where the expression has a typing. -/
theorem infer_complete (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) :
    ∀ (t : Term) {Γ Γ' : Ctx} {fx : TySubst → Effects} {fx' : Effects} {h : Option Ty} {τ' : Ty}
      {S : St} {ρ : TySubst}, Types D scope Γ' fx' t τ' → Sol D S ρ → CtxIs S ρ Γ Γ' →
      FxIs S ρ fx fx' → HintIs S ρ h τ' →
      Complete D (infer (sigs D) scope true Γ fx h t) S ρ fun S' ρ' o => Is S' ρ' o.type τ'
  | .var x, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | var hx =>
      obtain ⟨τ, hl, hτ⟩ := hΓ.lookup hx
      unfold infer; rw [hl]
      exact .finish hs hh _ _ hτ
  | .lit p l, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | lit hk hl =>
      unfold infer
      refine .bind (.fresh hs p hk) fun τ S₁ ρ₁ hs₁ hn₁ hτ => ?_
      refine .bind (.later hs₁ fun ρ' ha => by rw [hτ.at ha]; exact hl) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (hτ.next hn₂)
  | .const c, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | const =>
      unfold infer
      exact .finish hs hh _ _ (by cases c <;> exact .const rfl)
  | .list p .nil, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @list _ _ _ _ τ hwf _ =>
      unfold infer
      refine .bind (.fresh hs p (k := .any) (τ' := τ) rfl) fun τ S₁ ρ₁ hs₁ hn₁ hτ => ?_
      refine .bind (.later hs₁ fun ρ' ha => by rw [hτ.at ha]; exact hwf) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (.mkList (hτ.next hn₂))
  | .list p (.cons e es), Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | list hwf hes =>
      cases hes with
      | cons he hes =>
        unfold infer
        refine .bind (.parts? hs hh _) fun ps S₁ ρ₁ hs₁ hn₁ hp => ?_
        have hΓ₁ := hΓ.next hn₁; have hf₁ := hf.next hn₁; have hh₁ := hh.next hn₁
        refine .bind (infer_complete hD hw e he hs₁ hΓ₁ hf₁ (parts_list hp)) fun o S₂ ρ₂ hs₂ hn₂ ho => ?_
        have hΓ₂ := hΓ₁.next hn₂; have hf₂ := hf₁.next hn₂; have hh₂ := hh₁.next hn₂
        refine .bind (.later hs₂ fun ρ' ha => by rw [ho.at ha]; exact hwf) fun _ S₃ ρ₃ hs₃ hn₃ _ => ?_
        have ho₃ := ho.next hn₃
        refine .bind (inferAll_complete hD hw es hes hs₃ (hΓ₂.next hn₃) (hf₂.next hn₃) (.of_replicate ho₃ _))
          fun os S₄ ρ₄ hs₄ hn₄ _ => ?_
        exact .finish hs₄ ((hh₂.next hn₃).next hn₄) _ _ (.mkList (ho₃.next hn₄))
  | .tuple es, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | tuple hes hne =>
      unfold infer
      refine .bind (.parts? hs hh _) fun ps S₁ ρ₁ hs₁ hn₁ hp => ?_
      refine .bind (inferAll_complete hD hw es hes hs₁ (hΓ.next hn₁) (hf.next hn₁) (parts_tuple hp))
        fun os S₂ ρ₂ hs₂ hn₂ hos => ?_
      refine .bind (.later hs₂ fun ρ' ha e => hne (by rw [← hos.at ha, e]; rfl)) fun _ S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ (.mkTuple (hos.next hn₃))
  | .use p f, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @use _ _ _ _ d τs' hd hr ha hwf =>
      unfold infer
      have hsig : (sigs D).fn f = some ⟨d.typeParams, [], d.type⟩ := by simp [sigs, hd, hr]
      rw [hsig]
      have hlen : τs'.length = d.typeParams.length := ha.length_eq.symm
      simp only [← hlen]
      refine .bind (.freshes p τs' hs) fun τs S₁ ρ₁ hs₁ hn₁ hτs => ?_
      have hσ : ∀ {S ρ}, Are S ρ τs τs' → Is S ρ (d.type.substTys ((d.typeParams.map TypeParam.name).zip τs))
          (d.type.substTys (d.typeArgs τs')) := fun h =>
        .zip (names := d.typeParams.map TypeParam.name) ((hD.signatures d (List.mem_of_find?_eq_some hd)).2.1) (by rw [h.length, hlen, List.length_map]) h
      refine .bind (.later hs₁ fun ρ' h => ?_) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      · rw [hτs.at h, (hσ hτs).at h]; exact ⟨ha, hwf⟩
      · exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (hσ (hτs.next hn₂))
  | .variant p T C es, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @variant _ _ _ _ _ _ t τs' σs' hT hlen hwf hC hes =>
      unfold infer
      have hsig : (sigs D).variant T = some t := hT
      rw [hsig]
      simp only [← hlen]
      refine .bind (.freshes p τs' hs) fun τs S₁ ρ₁ hs₁ hn₁ hτs => ?_
      refine .bind (.later hs₁ fun ρ' h τ hτ => ?_) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      · exact hwf _ (by rw [← hτs.at h]; exact List.mem_map_of_mem hτ)
      have hτs₂ := hτs.next hn₂
      rw [VariantDecl.lookup_ctorsAt] at hC ⊢
      obtain ⟨φs, hφ, rfl⟩ := Option.map_eq_some_iff.1 hC
      rw [hφ]
      have hdecl := hD.paramsDeclared.payloads t (List.mem_of_find?_eq_some hT) _ (mem_of_lookup hφ)
      have hσs : Are S₂ ρ₂ (φs.map (Ty.substTys (t.typeArgs τs))) (φs.map (Ty.substTys (t.typeArgs τs'))) := by
        have hz : ∀ φ ∈ φs, Is S₂ ρ₂ (φ.substTys (t.typeArgs τs)) (φ.substTys (t.typeArgs τs')) := fun φ hφ =>
          .zip (hdecl φ hφ) (by rw [hτs₂.length, hlen]) hτs₂
        refine ⟨fun σ hσ => ?_, ?_⟩
        · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hσ; exact (hz φ hφ).1
        · rw [List.map_map]; exact List.map_congr_left fun φ hφ => (hz φ hφ).2
      have hn : (φs.map (Ty.substTys (t.typeArgs τs))).length = es.length := by
        rw [hσs.length]; exact hes.length_eq
      simp only [Option.map_some, hn, ↓reduceIte]
      refine .bind (inferAll_complete hD hw es hes hs₂ ((hΓ.next hn₁).next hn₂) ((hf.next hn₁).next hn₂) (.inr hσs))
        fun os S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ (.mkVariant (hτs₂.next hn₃))
  | .closure p q ps row b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @closure _ _ _ _ _ _ _ τs' r' hnd han hwf hb =>
      unfold infer
      have hlen := han.length_eq
      simp only [hnd, ↓reduceIte, ← hlen]
      refine .bind (.freshes p τs' hs) fun τs S₁ ρ₁ hs₁ hn₁ hτs => ?_
      refine .bind (.fresh hs₁ q (k := .any) (τ' := r') rfl) fun r S₂ ρ₂ hs₂ hn₂ hr => ?_
      have hn := hn₁.trans hn₂
      refine .bind (.parts? hs₂ (hh.next hn) _) fun hs' S₃ ρ₃ hs₃ hn₃ hp => ?_
      have hall : Are S₃ ρ₃ (τs ++ [r]) (τs' ++ [r']) :=
        ((hτs.next hn₂).next hn₃).append (.cons (hr.next hn₃) ⟨by simp, rfl⟩)
      refine .bind (P := fun _ _ _ => True) ?_ fun _ S₄ ρ₄ hs₄ hn₄ _ => ?_
      · rcases parts_fn hp with rfl | h'
        · unfold sames; exact .pure hs₃ trivial
        · exact .sames _ hs₃ h' hall
      have hn := (hn.trans hn₃).trans hn₄
      have hτs₄ := ((hτs.next hn₂).next hn₃).next hn₄
      refine .bind (.annotate _ hs₄ hτs₄ han fun σ hs hσ => ?_) fun _ S₅ ρ₅ hs₅ hn₅ _ => ?_
      · refine .written hw (fun T hT => hwf.2.1 T ?_) hs
        simp only [Ty.params, List.mem_append]
        exact .inl (mem_paramTysParams.2 ⟨_, List.mem_map_of_mem hσ, hT⟩)
      have hn := hn.trans hn₅
      have hτs₅ := hτs₄.next hn₅
      have hr₅ := ((hr.next hn₃).next hn₄).next hn₅
      refine .bind (infer_complete hD hw b hb hs₅ ((hΓ.next hn).closure ps hτs₅) (fun ρ' ha => ?_) (.some hr₅))
        fun o S₆ ρ₆ hs₆ hn₆ _ => ?_
      · simp only [hf.next hn ρ' ha, hr₅.at ha]
      have hτs₆ := hτs₅.next hn₆
      have hσ : ∀ {S ρ}, Are S ρ τs τs' → Is S ρ r r' →
          Is S ρ (.fn ((closureParams ps τs).map Param.sig) r row) (.fn (τs'.map (.let, ·)) r' row) := fun h h' => by
        rw [closureParams_let (by rw [h.length, hlen])]; exact .mkFn h h'
      refine .bind (.later hs₆ fun ρ' ha => ?_) fun _ S₇ ρ₇ hs₇ hn₇ _ => ?_
      · rw [(hσ hτs₆ (hr₅.next hn₆)).at ha]; exact hwf
      exact .finish hs₇ (hh.next ((hn.trans hn₆).trans hn₇)) _ _ (hσ (hτs₆.next hn₇) ((hr₅.next hn₆).next hn₇))
  | .call row f es, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @call _ _ _ _ _ τs' _ hc hes ha =>
      unfold infer
      refine .bind (infer_complete hD hw f hc hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      rw [← hes.length_eq]
      refine .bind (.callee hs₁ f ho) fun a S₂ ρ₂ hs₂ hn₂ h₂ => ?_
      obtain ⟨ps, r, σ⟩ := a
      obtain ⟨rfl, hr, hps⟩ := h₂
      have hn := hn₁.trans hn₂
      refine .bind (inferAll_complete hD hw es hes hs₂ (hΓ.next hn) (hf.next hn) (.inr hps))
        fun os S₃ ρ₃ hs₃ hn₃ _ => ?_
      refine .bind (.later hs₃ fun ρ' h => ?_) fun _ S₄ ρ₄ hs₄ hn₄ _ => ?_
      · rw [(hf.next hn).next hn₃ ρ' h]; exact ha
      exact .finish hs₄ (hh.next ((hn.trans hn₃).trans hn₄)) _ _ ((hr.next hn₃).next hn₄)
  | .bind m x ann e b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | bind hwf ha he hb =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf fun σ hσ => ?_) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      · rw [ha σ hσ]; exact .written hw hwf.2.1 hs
      refine .bind (.later hs₁ fun ρ' h => by rw [ho.at h]; exact hwf) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      have hn := hn₁.trans hn₂
      refine .bind (infer_complete hD hw b hb hs₂ ((hΓ.next hn).bind x m (ho.next hn₂)) (hf.next hn) (hh.next hn))
        fun ob S₃ ρ₃ hs₃ _ hob => .pure hs₃ hob
  | .seq a b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | seq ha hb =>
      unfold infer
      refine .bind (infer_complete hD hw a ha hs hΓ hf (.some (.const rfl))) fun o S₁ ρ₁ hs₁ hn₁ _ => ?_
      exact .bind (infer_complete hD hw b hb hs₁ (hΓ.next hn₁) (hf.next hn₁) (hh.next hn₁))
        fun ob S₃ ρ₃ hs₃ _ hob => .pure hs₃ hob
  | .ite c a b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | ite hwf hc ha hb =>
      unfold infer
      refine .bind (infer_complete hD hw c hc hs hΓ hf (.some (.const rfl))) fun oc S₁ ρ₁ hs₁ hn₁ _ => ?_
      refine .bind (infer_complete hD hw a ha hs₁ (hΓ.next hn₁) (hf.next hn₁) (hh.next hn₁)) fun oa S₂ ρ₂ hs₂ hn₂ hoa => ?_
      have hn := hn₁.trans hn₂
      refine .bind (.common hs₂ (hh.next hn) hoa) fun h' S₃ ρ₃ hs₃ hn₃ hh' => ?_
      have hn := hn.trans hn₃
      refine .bind (infer_complete hD hw b hb hs₃ (hΓ.next hn) (hf.next hn) hh') fun ob S₄ ρ₄ hs₄ hn₄ hob => ?_
      refine .bind (.later hs₄ fun ρ' h => by rw [hob.at h]; exact hwf) fun _ S₅ ρ₅ hs₅ hn₅ _ => ?_
      exact .pure hs₅ (hob.next hn₅)
  | .binary o a b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | binary ha hb hop =>
      unfold infer
      refine .bind (infer_complete hD hw a ha hs hΓ hf .none) fun oa S₁ ρ₁ hs₁ hn₁ hoa => ?_
      refine .bind (infer_complete hD hw b hb hs₁ (hΓ.next hn₁) (hf.next hn₁) (.some hoa)) fun ob S₂ ρ₂ hs₂ hn₂ _ => ?_
      have hoa := hoa.next hn₂
      refine .bind (.later hs₂ fun ρ' h => ?_) fun _ S₃ ρ₃ hs₃ hn₃ _ => ?_
      · simp only [hoa.at h, (result_is o hoa).at h]; exact hop
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ (result_is o (hoa.next hn₃))
  | .field e f, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    unfold infer
    cases ht with
    | @field _ _ _ _ R args r _ he hR hlen hl =>
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.known hs₁ e ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨args₀, rfl, hargs⟩ := Is.record hσ
      rw [RecordDecl.lookup_fieldsAt] at hl
      obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.1 hl
      have hR' : (sigs D).record R = some r := hR
      have hdecl := hD.paramsDeclared.fields r (List.mem_of_find?_eq_some hR) _ (mem_of_lookup hφ)
      simp only [hR', Option.filter_some, hargs.length, hlen, decide_true, ↓reduceIte, Option.bind_some,
        RecordDecl.lookup_fieldsAt, hφ, Option.map_some]
      exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (.zip hdecl (by rw [hargs.length, hlen]) hargs)
    | elem he hl =>
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.known hs₁ e ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τs, rfl, hτs⟩ := Is.tuple hσ
      rw [← hτs.2, positions, lookup_positionsFrom_map] at hl
      obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.1 hl
      have hτ' : (positions τs).lookup f = some τ := hτ
      simp only [hτ']
      refine .finish hs₂ ((hh.next hn₁).next hn₂) _ _ ⟨hτs.1 τ ?_, rfl⟩
      exact mem_positionsFrom (mem_of_lookup hτ)
  | .index e i, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | index he hi =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.known hs₁ e ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, rfl, hτ⟩ := Is.list hσ
      have hn := hn₁.trans hn₂
      refine .bind (infer_complete hD hw i hi hs₂ (hΓ.next hn) (hf.next hn) (.some (.const rfl))) fun oi S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .finish hs₃ ((hh.next hn).next hn₃) _ _ (hτ.next hn₃)
  | .len e, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | len he =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.known hs₁ e ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, rfl, hτ⟩ := Is.list hσ
      exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (.const rfl)
  | .push x e, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | push hx he =>
      obtain ⟨τ₀, hl, hτ₀⟩ := hΓ.lookup hx
      unfold infer; rw [hl]
      refine .bind (.known hs (.var x) hτ₀) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, rfl, hτ⟩ := Is.list hσ
      refine .bind (infer_complete hD hw e he hs₂ (hΓ.next hn₂) (hf.next hn₂) (.some hτ)) fun o S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .finish hs₃ ((hh.next hn₂).next hn₃) _ _ (.const rfl)
  | .forIn x e b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | forIn hwf he hb =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.known hs₁ e ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, rfl, hτ⟩ := Is.list hσ
      have hn := hn₁.trans hn₂
      refine .bind (infer_complete hD hw b hb hs₂ ((hΓ.next hn).bind x false hτ)
        (fun ρ' ha => by simp only [hf.next hn ρ' ha]) (.some (.const rfl))) fun ob S₃ ρ₃ hs₃ hn₃ _ => ?_
      refine .bind (.later hs₃ fun ρ' h => by rw [(hτ.next hn₃).at h]; exact hwf) fun _ S₄ ρ₄ hs₄ hn₄ _ => ?_
      exact .finish hs₄ (((hh.next hn).next hn₃).next hn₄) _ _ (.const rfl)
  | .range x i a b body, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @range _ _ _ _ _ _ _ k ha hb hbody =>
      unfold infer
      refine .bind (infer_complete hD hw a ha hs hΓ hf .none) fun oa S₁ ρ₁ hs₁ hn₁ hoa => ?_
      refine .bind (infer_complete hD hw b hb hs₁ (hΓ.next hn₁) (hf.next hn₁) (.some hoa)) fun ob S₂ ρ₂ hs₂ hn₂ _ => ?_
      have hn := hn₁.trans hn₂
      have hoa := hoa.next hn₂
      refine .bind (infer_complete hD hw body hbody hs₂ ((hΓ.next hn).bind x false hoa)
        (fun ρ' ha => by simp only [hf.next hn ρ' ha]) (.some (.const rfl))) fun o S₃ ρ₃ hs₃ hn₃ _ => ?_
      refine .bind (.later hs₃ fun ρ' h => ⟨k, (hoa.next hn₃).at h⟩) fun _ S₄ ρ₄ hs₄ hn₄ _ => ?_
      exact .finish hs₄ (((hh.next hn).next hn₃).next hn₄) _ _ (.const rfl)
  | .stop, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | stop => unfold infer; exact .finish hs hh _ _ (.const rfl)

/-- Expressions in a row keep their typings too. -/
theorem inferAll_complete (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) :
    ∀ (es : Terms) {Γ Γ' : Ctx} {fx : TySubst → Effects} {fx' : Effects} {hs' : List Ty} {τs' : List Ty}
      {S : St} {ρ : TySubst}, TypesAll D scope Γ' fx' es τs' → Sol D S ρ → CtxIs S ρ Γ Γ' →
      FxIs S ρ fx fx' → HintsAre S ρ hs' τs' →
      Complete D (inferAll (sigs D) scope true Γ fx hs' es) S ρ fun S' ρ' os => Are S' ρ' os.types τs'
  | .nil, _, _, _, _, _, _, _, _, ht, hs, _, _, _ => by
    cases ht
    unfold inferAll
    exact .pure hs ⟨by simp, rfl⟩
  | .cons e es, _, _, _, _, _, _, _, _, ht, hs, hΓ, hf, hh => by
    cases ht with
    | cons he hes =>
      unfold inferAll
      refine .bind (infer_complete hD hw e he hs hΓ hf hh.head) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (inferAll_complete hD hw es hes hs₁ (hΓ.next hn₁) (hf.next hn₁) (hh.tail.next hn₁))
        fun os S₂ ρ₂ hs₂ hn₂ hos => ?_
      exact .pure hs₂ (.cons (ho.next hn₂) hos)

end

end Stilt.Inference
