import Stilt.Inference.CompletePatterns

/-!
# Inference gives the most general answer

`infer_complete`, by induction on the body, and what it says of a body that inference starts:
every typing of the body is an instance of what inference gives.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope}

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
  | .record p R fs es, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | @record _ _ _ _ _ _ r τs' σs' hR hlen hwf hp hσ hes =>
      unfold infer
      have hsig : (sigs D).record R = some r := hR
      have hn : fs.length = es.length := (fieldTypes_length hσ).symm.trans hes.length_eq
      simp only [hsig, hp, hn, and_self, ↓reduceIte, ← hlen]
      refine .bind (.freshes p τs' hs) fun τs S₁ ρ₁ hs₁ hn₁ hτs => ?_
      refine .bind (.later hs₁ fun ρ' h τ hτ => ?_) fun _ S₂ ρ₂ hs₂ hn₂ _ => ?_
      · exact hwf _ (by rw [← hτs.at h]; exact List.mem_map_of_mem hτ)
      have hτs₂ := hτs.next hn₂
      obtain ⟨σs, hσ₂, hσs⟩ := fieldTypes_is (fun f τ' hl => RecordDecl.fields_is hD hR hτs₂ hlen hl) hσ
      simp only [hσ₂]
      refine .bind (inferAll_complete hD hw es hes hs₂ ((hΓ.next hn₁).next hn₂) ((hf.next hn₁).next hn₂) (.inr hσs))
        fun os S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ (Frame.make_is (F := .record R _) (hτs₂.next hn₃) rfl)
  | .closure p q ps row b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | closure hnd han hwf hb =>
      unfold infer
      exact .closureOf hw hs hΓ hf hh hnd han hwf fun _ _ _ _ hs hΓ hf hh => infer_complete hD hw b hb hs hΓ hf hh
  | .keyPath p q row x b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | keyPath ht =>
      cases ht with
      | closure hnd han hwf hb =>
        unfold infer
        refine .bind (.parts? hs hh _) fun ps S₁ ρ₁ hs₁ hn₁ _ => ?_
        split
        · trivial
        · exact .closureOf hw hs₁ (hΓ.next hn₁) (hf.next hn₁) (hh.next hn₁) hnd han hwf
            fun _ _ _ _ hs hΓ hf hh => infer_complete hD hw b hb hs hΓ hf hh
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
  | .«match» p e as, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | «match» hwf he hex hnil has =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (inferArms_complete hD hw as has hs₁ (hΓ.next hn₁) (hf.next hn₁) ho (hh.next hn₁)
        fun _ => (Classical.em (as = .nil)).elim (fun h => .inr (hnil h)) .inl) fun os S₂ ρ₂ hs₂ hn₂ hos => ?_
      refine .bind (.later hs₂ fun ρ' ha => ?_) fun _ S₃ ρ₃ hs₃ hn₃ _ => .pure hs₃ (hos.next hn₃)
      rw [hos.at ha, (ho.next hn₂).at ha]
      exact ⟨hwf, hex⟩
  | .binary o a b, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | binary ha hb hop =>
      unfold infer
      refine .bind (infer_complete hD hw a ha hs hΓ hf .none) fun oa S₀ ρ₀ hs₀ hn₀ hoa => ?_
      refine .bind (.resolve hs₀ hoa) fun σ S₁ ρ₁ hs₁ hn₁' hσ => ?_
      have hn₁ := hn₀.trans hn₁'
      have hoa := hoa.next hn₁'
      rw [defined_is hσ.1 hop]
      refine .bind (infer_complete hD hw b hb hs₁ (hΓ.next hn₁) (hf.next hn₁) (.some hoa)) fun ob S₂ ρ₂ hs₂ hn₂ _ => ?_
      have hoa := hoa.next hn₂
      refine .bind (.later hs₂ fun ρ' h => ?_) fun _ S₃ ρ₃ hs₃ hn₃ _ => ?_
      · simp only [hoa.at h, (result_is o hoa).at h]; exact hop
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ (result_is o (hoa.next hn₃))
  | .field e f, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | field he hr =>
      unfold infer
      refine .bind (infer_complete hD hw e he hs hΓ hf .none) fun o S₁ ρ₁ hs₁ hn₁ ho => ?_
      refine .bind (.resolve hs₁ ho) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      refine .bind (.reads hD e hr hs₂ hσ.1 hσ.2) fun r S₃ ρ₃ hs₃ hn₃ hr => ?_
      exact .finish hs₃ (((hh.next hn₁).next hn₂).next hn₃) _ _ hr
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
  | .assign p e, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | assign hp he =>
      unfold infer
      refine .bind (inferPlace_complete hD hw p hp hs hΓ hf) fun P S₁ ρ₁ hs₁ hn₁ hP => ?_
      refine .bind (infer_complete hD hw e he hs₁ (hΓ.next hn₁) (hf.next hn₁) (.some hP)) fun o S₂ ρ₂ hs₂ hn₂ _ => ?_
      exact .finish hs₂ ((hh.next hn₁).next hn₂) _ _ (.const rfl)
  | .hole p, Γ, Γ', fx, fx', h, τ', S, ρ, ht, hs, hΓ, hf, hh => by
    cases ht with
    | hole =>
      unfold infer
      exact .bind (.fresh hs p rfl) fun τ S₁ ρ₁ hs₁ hn₁ hτ => .finish hs₁ (hh.next hn₁) _ _ hτ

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

/-- Arms keep their typings too. -/
theorem inferArms_complete (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) {t : Term}
    {p₀ : Nat} : ∀ (as : Arms) {Γ Γ' : Ctx} {fx : TySubst → Effects} {fx' : Effects} {h : Option Ty} {σ σ' τ' : Ty}
      {S : St} {ρ : TySubst}, TypesArms D scope Γ' fx' σ' as τ' → Sol D S ρ → CtxIs S ρ Γ Γ' → FxIs S ρ fx fx' →
      Is S ρ σ σ' → HintIs S ρ h τ' → (h = none → as ≠ .nil ∨ τ' = .never) →
      Complete D (inferArms (sigs D) scope true Γ fx t p₀ σ h as) S ρ fun S' ρ' os =>
        Is S' ρ' (os.type.getD .never) τ'
  | .nil, _, _, _, _, h, _, _, _, _, _, _, hs, _, _, _, hh, hn => by
    unfold inferArms
    refine .pure hs ?_
    cases h with
    | none =>
      rcases hn rfl with h | rfl
      · exact absurd rfl h
      · exact .const rfl
    | some τ => exact hh τ rfl
  | .cons p b as, _, _, _, _, _, _, _, _, _, _, ht, hs, hΓ, hf, hσ, hh, _ => by
    cases ht with
    | cons hp hc hnd hb has =>
      unfold inferArms
      simp only [hnd, ↓reduceIte]
      refine .bind (.binds hD t p₀ hp hc hs hσ) fun σs S₁ ρ₁ hs₁ hn₁ hσs => ?_
      refine .bind (infer_complete hD hw b hb hs₁ ((hΓ.next hn₁).bindAll _ hσs) (hf.next hn₁) (hh.next hn₁))
        fun o S₂ ρ₂ hs₂ hn₂ ho => ?_
      have hn := hn₁.trans hn₂
      refine .bind (.arm_common hs₂ (hh.next hn) ho) fun h' S₃ ρ₃ hs₃ hn₃ hh' => ?_
      have hn := hn.trans hn₃
      exact .bind (inferArms_complete hD hw as has hs₃ (hΓ.next hn) (hf.next hn) (hσ.next hn) hh'.1
        fun h => .inr (hh'.2 h)) fun os _ _ hs₄ _ hos => .pure hs₄ hos
  | .guarded p g b as, _, _, _, _, _, _, _, _, _, _, ht, hs, hΓ, hf, hσ, hh, _ => by
    cases ht with
    | guarded hp hc hnd hg hb has =>
      unfold inferArms
      simp only [hnd, ↓reduceIte]
      refine .bind (.binds hD t p₀ hp hc hs hσ) fun σs S₁ ρ₁ hs₁ hn₁ hσs => ?_
      refine .bind (infer_complete hD hw g hg hs₁ ((hΓ.next hn₁).bindAll _ hσs) (hf.next hn₁) (.some (.const rfl)))
        fun og S₂ ρ₂ hs₂ hn₂ _ => ?_
      have hn := hn₁.trans hn₂
      refine .bind (infer_complete hD hw b hb hs₂ ((hΓ.next hn).bindAll _ (hσs.next hn₂)) (hf.next hn) (hh.next hn))
        fun o S₃ ρ₃ hs₃ hn₃ ho => ?_
      have hn := hn.trans hn₃
      refine .bind (.arm_common hs₃ (hh.next hn) ho) fun h' S₄ ρ₄ hs₄ hn₄ hh' => ?_
      have hn := hn.trans hn₄
      exact .bind (inferArms_complete hD hw as has hs₄ (hΓ.next hn) (hf.next hn) (hσ.next hn) hh'.1
        fun h => .inr (hh'.2 h)) fun os _ _ hs₅ _ hos => .pure hs₅ hos

/-- A place keeps its typings too: what isn't a place in inference has no type as one. -/
theorem inferPlace_complete (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) :
    ∀ (t : Term) {Γ Γ' : Ctx} {fx : TySubst → Effects} {fx' : Effects} {τ' : Ty} {S : St} {ρ : TySubst},
      PlaceTypes D scope Γ' fx' t τ' → Sol D S ρ → CtxIs S ρ Γ Γ' → FxIs S ρ fx fx' →
      Complete D (inferPlace (sigs D) scope true Γ fx t) S ρ fun S' ρ' P => Is S' ρ' P.type τ'
  | .var x, _, _, _, _, _, _, _, ht, hs, hΓ, _ => by
    cases ht with
    | var hx =>
      obtain ⟨τ, hl, hτ⟩ := hΓ.lookup hx
      unfold inferPlace; rw [hl]
      exact .pure hs hτ
  | .field e f, _, _, _, _, _, _, _, ht, hs, hΓ, hf => by
    cases ht with
    | field he hl =>
      unfold inferPlace
      refine .bind (inferPlace_complete hD hw e he hs hΓ hf) fun P S₁ ρ₁ hs₁ hn₁ hP => ?_
      refine .bind (.known hs₁ e hP) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, hτ, hi⟩ := fieldOf_is hD hσ hl
      rw [fieldOf_noOption hτ, hτ]
      exact .pure hs₂ hi
  | .index e i, _, _, _, _, _, _, _, ht, hs, hΓ, hf => by
    cases ht with
    | index he hi =>
      unfold inferPlace
      refine .bind (inferPlace_complete hD hw e he hs hΓ hf) fun P S₁ ρ₁ hs₁ hn₁ hP => ?_
      refine .bind (.known hs₁ e hP) fun σ S₂ ρ₂ hs₂ hn₂ hσ => ?_
      obtain ⟨τ, rfl, hτ⟩ := Is.list hσ
      have hn := hn₁.trans hn₂
      refine .bind (infer_complete hD hw i hi hs₂ (hΓ.next hn) (hf.next hn) (.some (.const rfl))) fun oi S₃ ρ₃ hs₃ hn₃ _ => ?_
      exact .pure hs₃ (hτ.next hn₃)
  | .lit .., _, _, _, _, _, _, _, ht, _, _, _ | .const _, _, _, _, _, _, _, _, ht, _, _, _
  | .list .., _, _, _, _, _, _, _, ht, _, _, _ | .tuple _, _, _, _, _, _, _, _, ht, _, _, _
  | .use .., _, _, _, _, _, _, _, ht, _, _, _ | .variant .., _, _, _, _, _, _, _, ht, _, _, _
  | .closure .., _, _, _, _, _, _, _, ht, _, _, _ | .keyPath .., _, _, _, _, _, _, _, ht, _, _, _
  | .record .., _, _, _, _, _, _, _, ht, _, _, _ | .«match» .., _, _, _, _, _, _, _, ht, _, _, _
  | .call .., _, _, _, _, _, _, _, ht, _, _, _ | .bind .., _, _, _, _, _, _, _, ht, _, _, _
  | .seq .., _, _, _, _, _, _, _, ht, _, _, _ | .ite .., _, _, _, _, _, _, _, ht, _, _, _
  | .binary .., _, _, _, _, _, _, _, ht, _, _, _ | .len _, _, _, _, _, _, _, _, ht, _, _, _
  | .push .., _, _, _, _, _, _, _, ht, _, _, _ | .forIn .., _, _, _, _, _, _, _, ht, _, _, _
  | .range .., _, _, _, _, _, _, _, ht, _, _, _ | .assign .., _, _, _, _, _, _, _, ht, _, _, _
  | .stop, _, _, _, _, _, _, _, ht, _, _, _ | .hole _, _, _, _, _, _, _, _, ht, _, _, _ => nomatch ht

end

end Stilt.Inference
