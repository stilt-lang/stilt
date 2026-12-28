import Stilt.Inference.PatternTypes
import Stilt.Inference.Reads

/-!
# What inference gives is typed: the induction

`infer_typed`, by induction on the body.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {strict : Bool}

mutual

/-- What inference gives is typed (types.inferred-per-body): in every instantiation of the
unknowns that agrees with what it decided and meets what the body must meet, the expression it
gives has the type it gives, by the typing rules of the calculus, where an expression checked
against an expected type has a type that fits it (types.expected-types). -/
theorem infer_typed (hD : D.WellFormed) (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty) :
    ∀ t : Term, Sound D (infer (sigs D) scope strict Γ fx h t) fun ρ o => o.Typed D scope Γ fx h ρ
  | .var x => by
    unfold infer
    split
    · rename_i b hb
      exact .given (.ends fun ρ _ => .var (Ctx.lookup_substTys ρ hb))
    · exact .fail
  | .lit p l => by
    unfold infer
    refine .given (.step (.fresh _ _) fun τ => .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨-, hl⟩
    simp only
    generalize τ.substTys ρ = σ at hl
    cases l with
    | int n =>
      cases σ <;> simp only [Lit.Fits] at hl
      · exact .int hl
      · refine .shaped (k := .intFloat) ⟨_, _, rfl, hl.2.1⟩ (.op (.float hl.2.2) .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl))
    | float m s e =>
      cases σ <;> simp only [Lit.Fits] at hl
      exact .op (.float hl) .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)
  | .const c => by
    unfold infer
    refine .given (.ends fun ρ _ => ?_)
    cases c
    · exact .bool
    · exact .op .str .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)
    · exact .unit
  | .list p .nil => by
    unfold infer
    refine .given (.step (.fresh _ _) fun τ => .step (.later _) fun _ => .ends ?_)
    exact fun ρ h => .list h.2 .nil
  | .list p (.cons e es) => by
    unfold infer
    refine .given (.step (.parts? _ _) fun hs => .step (infer_typed hD Γ fx _ e) fun o =>
      .step (.later _) fun _ => .step (inferAll_typed hD Γ fx _ es) fun os => .ends ?_)
    rintro ρ ⟨⟨⟨-, ho⟩, hw⟩, hos⟩
    obtain ⟨σ, he, hf⟩ := ho.fits
    have hos := hos.full (by simp)
    refine .list hw (.cons he hf ?_)
    have hl : (os.exprs ρ).length = es.length := by simpa using exprsFit_length hos
    rw [hl]
    simpa using hos
  | .tuple es => by
    unfold infer
    refine .given (.step (.parts? _ _) fun hs => .step (inferAll_typed hD Γ fx _ es) fun os =>
      .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨⟨-, hos⟩, hne⟩
    simp only [Ty.substTys, substTyList_eq_map]
    exact .op (.tuple (by simpa using hne)) hos.1 (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)
  | .use p f => by
    unfold infer
    split
    · rename_i ps τ hf
      obtain ⟨d, hd, hdσ⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨rfl, hr, rfl⟩ := FnSig.mk.inj hdσ
      refine .given (.step (.freshes _ _) fun τs => .step (.later _) fun _ => .ends ?_)
      rintro ρ ⟨⟨-, hlen⟩, ha, hw⟩
      have hsig := (hD.signatures d (List.mem_of_find?_eq_some hd)).2.1
      have he := Ty.substTys_zip_substTys (names := d.typeParams.map TypeParam.name) hsig
        (τs := τs) (by simpa using hlen) ρ
      simp only
      rw [he, ← FnDecl.typeArgs] at hw ⊢
      have := HasType.fnRef (D := D) (scope := scope) (Γ := Γ.substTys ρ) (fx := fx ρ)
        (types := τs.map (Ty.substTys ρ)) (rows := []) hd (by simp [hr]) (by rw [hr]; exact Ty.instantiableBy_nil _)
        (by simp) (by rw [hr]; simpa [Ty.substRows_nil] using hw) (by rw [hr]; intro v E ρ' r _ h; cases h) ha
      rw [hr] at this
      simpa [Ty.substRows_nil] using this
    · exact .fail
  | .variant p T C es => by
    unfold infer
    split
    · rename_i t ht
      refine .given (.step (.freshes _ _) fun τs => .step (.later _) fun _ => ?_)
      split
      · rename_i σs hσ
        split
        · rename_i hl
          refine .step (inferAll_typed hD Γ fx _ es) fun os => .ends ?_
          rintro ρ ⟨⟨⟨-, hlen⟩, hw⟩, hos⟩
          simp only [Ty.substTys, substTyList_eq_map]
          exact .variant ht (by simpa using hlen) (by simpa using hw)
            (hD.lookup_ctorsAt_substTys ρ ht hlen hσ) (hos.full hl)
        · exact .fail
      · exact .fail
    · exact .fail
  | .record p R fs es => by
    unfold infer
    split
    · rename_i r hr
      split
      · rename_i hp
        refine .given (.step (.freshes _ _) fun τs => .step (.later _) fun _ => ?_)
        split
        · rename_i σs hσ
          refine .step (inferAll_typed hD Γ fx _ es) fun os => .ends ?_
          rintro ρ ⟨⟨⟨-, hlen⟩, hw⟩, hos⟩
          have hos := hos.full ((fieldTypes_length hσ).trans hp.2)
          have hl : fs.length = (os.exprs ρ).length := by
            rw [exprsFit_length hos, List.length_map, fieldTypes_length hσ]
          simp only [Ty.substTys, substTyList_eq_map]
          refine .record hr (by simpa using hlen) (by simpa using hw) ?_
            (fieldsFit (hD.fieldsAt_substTys ρ hr hlen) hσ hos)
          rw [List.map_fst_zip (Nat.le_of_eq hl)]
          exact hp.1
        · exact .fail
      · exact .fail
    · exact .fail
  | .closure p q ps row b => by
    unfold infer
    exact .closureOf fun τs r => infer_typed hD _ _ _ b
  | .keyPath p q row x b => by
    unfold infer
    refine .given (.step (.parts? _ _) fun hs => ?_)
    split
    · exact .fail
    · exact (Sound.closureOf fun τs r => infer_typed hD _ _ _ b).imp fun _ _ h _ => h
  | .call row f es => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none f) fun o => .step (.callee _ _ _ _) fun ⟨ps, r, σ⟩ =>
      .step (inferAll_typed hD Γ fx _ es) fun os => .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨⟨⟨⟨-, ho⟩, he, hlen, hlet⟩, hos⟩, ha⟩
    have ho : HasType .. := ho
    rw [he, Ty.substTys, substParamTys_eq_map] at ho
    refine .call ho (argsFit (fun p hp => ?_) ?_) ha
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hlet q hq
    · simpa [Function.comp_def] using hos.full (by simpa using hlen)
  | .bind m x ann e b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx ann e) fun o => .step (.later _) fun _ =>
      .bind (infer_typed hD _ fx h b) (fun ob => .pure (P := fun _ o' => o' = _) fun _ => rfl) ?_)
    rintro ρ ob _ hb rfl ⟨⟨-, ho⟩, hw⟩
    obtain ⟨σ, he, hf⟩ := ho.fits
    cases h with
    | none =>
      cases m
      · exact .letIn hw he hf hb
      · exact .varIn hw he hf hb
    | some τ =>
      obtain ⟨ht, σ', hb, hf'⟩ := hb
      refine ⟨ht, σ', ?_, hf'⟩
      cases m
      · exact .letIn hw he hf hb
      · exact .varIn hw he hf hb
  | .seq a b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx _ a) fun o =>
      .bind (infer_typed hD _ fx h b) (fun ob => .pure (P := fun _ o' => o' = _) fun _ => rfl) ?_)
    rintro ρ ob _ hb rfl ⟨-, -, σ, he, hf⟩
    cases h with
    | none => exact .seq he hf hb
    | some τ => obtain ⟨ht, σ', hb, hf'⟩ := hb; exact ⟨ht, σ', .seq he hf hb, hf'⟩
  | .ite c a b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx _ c) fun oc => .step (infer_typed hD Γ fx h a) fun oa =>
      .step (.common _ _) fun h' => .step (infer_typed hD Γ fx h' b) fun ob =>
      .bind (.later _) (fun _ => .pure (P := fun _ o' => o' = _) fun _ => rfl) ?_)
    rintro ρ _ _ hw rfl ⟨⟨⟨⟨-, -, σc, hc, hfc⟩, ha⟩, hj⟩, hb⟩
    obtain ⟨σb, hb', hfb⟩ := hb.fits
    obtain ⟨σa, ha', hfa⟩ := ha.fits
    have key : Fits σa (ob.type.substTys ρ) := by
      rcases hj with ⟨rfl, hs⟩ | ⟨rfl, rfl | ⟨rfl, hn⟩⟩
      · obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 hs
        rw [hb.1, ← ha.1]; exact hfa
      · rw [hb.1]; exact hfa
      · have ha : HasType .. := ha
        rw [hn] at hfa
        cases hfa
        · exact .never _
        · exact .never _
    have hif := HasType.if hw hc hfc ha' key hb' hfb
    cases h with
    | none => exact hif
    | some τ =>
      rcases hj with ⟨rfl, -⟩ | ⟨h, -⟩
      · exact ⟨hb.1, _, hif, by rw [hb.1]; exact .refl _⟩
      · cases h
  | .«match» p e as => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (inferArms_typed hD Γ fx _ p _ h as) fun os =>
      .bind (.later _) (fun _ => .pure (P := fun _ o' => o' = _) fun _ => rfl) ?_)
    rintro ρ _ _ hw rfl ⟨⟨-, ho⟩, hr, hs, hh⟩
    have ho : HasType .. := ho
    have hm := HasType.match hw.1 ho (hr ▸ hw.2) hs
    cases h with
    | none => exact hm
    | some τ => rw [hh τ rfl] at hm ⊢; exact ⟨rfl, _, hm, .refl _⟩
  | .binary o a b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none a) fun oa => .step (.resolve _) fun _ => ?_)
    split
    · exact .fail
    refine .step (infer_typed hD Γ fx _ b) fun ob => .step (.later _) fun _ => .ends ?_
    rintro ρ ⟨⟨⟨⟨-, ha⟩, -⟩, -, σ, hb, hf⟩, ho⟩
    exact .op ho.1 (.cons ha (.refl _) (.cons hb hf .nil)) ho.2.1 ho.2.2.1 (fun h => by rw [ho.2.2.2] at h; cases h)
  | .field e f => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (.resolve _) fun σ =>
      .step (.reads hD e f σ) fun r => .ends ?_)
    rintro ρ ⟨⟨⟨-, ho⟩, hσ⟩, hr⟩
    have ho : HasType .. := ho
    exact hr.typed _ _ _ (hσ ▸ ho)
  | .index e i => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (.known _ _ _) fun σ => ?_)
    split
    · refine .step (infer_typed hD Γ fx _ i) fun oi => .ends ?_
      rintro ρ ⟨⟨⟨-, ho⟩, hσ⟩, -, σi, hi, hf⟩
      have ho : HasType .. := ho
      rw [← hσ] at ho
      exact .index ho hi hf
    · exact .fail
  | .len e => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (.known _ _ _) fun σ => ?_)
    split
    · refine .ends ?_
      rintro ρ ⟨⟨-, ho⟩, hσ⟩
      have ho : HasType .. := ho
      rw [← hσ] at ho
      exact .op (.list .len) (.cons ho (.refl _) .nil) (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)
    · exact .fail
  | .push x e => by
    unfold infer
    split
    · rename_i σ₀ hx
      refine .given (.step (.known _ _ _) fun σ => ?_)
      split
      · refine .step (infer_typed hD Γ fx _ e) fun o => .ends ?_
        rintro ρ ⟨⟨-, hσ⟩, -, σe, he, hf⟩
        have hx := Ctx.lookup_substTys ρ hx
        rw [← hσ] at hx
        exact .assign (.mk hx .nil) (.op (.list .push) (.cons (.var hx) (.refl _) (.cons he hf .nil))
          (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)) (.refl _)
      · exact .fail
    · exact .fail
  | .forIn x e b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (.known _ _ _) fun σ => ?_)
    split
    · refine .step (infer_typed hD _ _ _ b) fun ob => .step (.later _) fun _ => .ends ?_
      rintro ρ ⟨⟨⟨⟨-, ho⟩, hσ⟩, -, σb, hb, hf⟩, hw⟩
      have ho : HasType .. := ho
      rw [← hσ] at ho
      exact .for hw ho hb hf
    · exact .fail
  | .range x i a b body => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none a) fun oa => .step (infer_typed hD Γ fx _ b) fun ob =>
      .step (infer_typed hD _ _ _ body) fun o => .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨⟨⟨⟨-, ha⟩, -, σb, hb, hfb⟩, -, σ, ho, hf⟩, k, hk⟩
    have ha : HasType .. := ha
    simp only [substTys_map] at ho
    simp only
    rw [hk] at ha hfb ho ⊢
    exact .for (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.rows, Ty.params, Ty.ViewsViewable, Ty.views]) (.op (.list .range) (.cons ha (.refl _) (.cons hb hfb .nil))
      (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl)) ho hf
  | .stop => by
    unfold infer
    exact .given (.ends fun ρ _ => .op (.panic rfl) .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl))

  | .assign p e => by
    unfold infer
    refine .given (.step (inferPlace_typed hD Γ fx p) fun P => .step (infer_typed hD Γ fx _ e) fun o => .ends ?_)
    rintro ρ ⟨⟨-, hP⟩, -, σ, he, hf⟩
    exact .assign hP he hf
  | .hole p => by
    unfold infer
    exact .given (.step (.fresh _ _) fun τ => .ends fun ρ _ =>
      .op (.panic rfl) .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (Op.noIo rfl))

/-- Expressions in a row fit their types, the expected ones as far as those go. -/
theorem inferAll_typed (hD : D.WellFormed) (Γ : Ctx) (fx : TySubst → Effects) :
    ∀ (hs : List Ty) (es : Terms), Sound D (inferAll (sigs D) scope strict Γ fx hs es)
      fun ρ os => os.Typed D scope Γ fx hs es.length ρ
  | hs, .nil => by
    unfold inferAll
    exact .pure fun ρ => ⟨.nil, rfl, fun h => by simp [Terms.length] at h; simp [h]⟩
  | hs, .cons e es => by
    unfold inferAll
    refine .given (.step (infer_typed hD Γ fx _ e) fun o =>
      .bind (inferAll_typed hD Γ fx _ es) (fun ob => .pure (P := fun _ o' => o' = _) fun _ => rfl) ?_)
    rintro ρ os _ hos rfl ⟨-, ho⟩
    obtain ⟨σ, he, hf⟩ := ho.fits
    refine ⟨.cons he hf hos.1, congrArg Nat.succ hos.2.1, fun hn => ?_⟩
    cases hs with
    | nil => rfl
    | cons τ hs =>
      simp only [List.length_cons, List.take_succ_cons]
      rw [show o.type = τ from ho.1, show List.take hs.length os.types = hs from hos.2.2 (by simpa [Terms.length] using hn)]

/-- Arms fit the type that inference gives them, with their patterns' names at the types of what
they match (patterns.arm-types). -/
theorem inferArms_typed (hD : D.WellFormed) (Γ : Ctx) (fx : TySubst → Effects) (t : Term) (p₀ : Nat) (σ : Ty) :
    ∀ (h : Option Ty) (as : Arms), Sound D (inferArms (sigs D) scope strict Γ fx t p₀ σ h as)
      fun ρ os => os.Typed D scope Γ fx σ h as ρ
  | h, .nil => by
    unfold inferArms
    exact .pure fun ρ => ⟨rfl, .nil, fun _ h => h⟩
  | h, .cons p b as => by
    unfold inferArms
    split
    · rename_i hn
      refine .given (.step (.binds hD t p₀ σ p) fun σs => .step (infer_typed hD _ fx h b) fun o =>
        .step (.common _ _) fun h' => .bind (inferArms_typed hD Γ fx t p₀ σ h' as)
          (fun os => .pure (P := fun _ os' => os' = _) fun _ => rfl) ?_)
      rintro ρ os _ ⟨hr, hs, hh⟩ rfl ⟨⟨⟨-, hp⟩, ho⟩, hj⟩
      obtain ⟨⟨δ, hb, hf⟩, hh⟩ := body_fits ho hj hh
      rw [Ctx.bindAll_substTys_map] at hb
      refine ⟨?_, .cons hp rfl hn .none hb hf hs, hh⟩
      unfold Arms.rows
      rw [← hr]
      cases hc : p.hasConst <;> simp [armRows, Arm.counts, hc]
    · exact .fail
  | h, .guarded p g b as => by
    unfold inferArms
    split
    · rename_i hn
      refine .given (.step (.binds hD t p₀ σ p) fun σs => .step (infer_typed hD _ fx _ g) fun og =>
        .step (infer_typed hD _ fx h b) fun o => .step (.common _ _) fun h' =>
          .bind (inferArms_typed hD Γ fx t p₀ σ h' as) (fun os => .pure (P := fun _ os' => os' = _) fun _ => rfl) ?_)
      rintro ρ os _ ⟨hr, hs, hh⟩ rfl ⟨⟨⟨⟨-, hp⟩, -, δg, hg, hfg⟩, ho⟩, hj⟩
      obtain ⟨⟨δ, hb, hf⟩, hh⟩ := body_fits ho hj hh
      rw [Ctx.bindAll_substTys_map] at hb hg
      refine ⟨?_, .cons hp rfl hn (.some hg hfg) hb hf hs, hh⟩
      unfold Arms.rows
      rw [← hr]
      simp [armRows, Arm.counts]
    · exact .fail

/-- What inference takes for a place is one, which an assignment may change
(expressions.mutable-places). -/
theorem inferPlace_typed (hD : D.WellFormed) (Γ : Ctx) (fx : TySubst → Effects) :
    ∀ t : Term, Sound D (inferPlace (sigs D) scope strict Γ fx t) fun ρ P => P.Typed D scope Γ fx ρ
  | .var x => by
    unfold inferPlace
    split
    · rename_i τ hx
      exact .pure fun ρ => .mk (Ctx.lookup_substTys ρ hx) .nil
    · exact .fail
  | .field e f => by
    unfold inferPlace
    refine .given (.step (inferPlace_typed hD Γ fx e) fun P => .step (.known _ _ _) fun σ => ?_)
    split
    · exact .step (.reads hD e f σ) fun _ => .fail
    · rename_i τ _ hτ
      refine .pure ?_
      rintro ρ ⟨⟨-, hP⟩, hσ⟩
      have hP : PlaceFits .. := hP
      rw [← hσ] at hP
      refine placeFits_follow hP ?_
      unfold Sigs.fieldOf at hτ
      split at hτ
      · obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 hτ
        obtain ⟨hr, hlen⟩ := Option.filter_eq_some_iff.1 hr
        have hlen := of_decide_eq_true hlen
        simp only [Ty.substTys, substTyList_eq_map]
        exact .field hr (by simpa using hlen) (hD.lookup_fieldsAt_substTys ρ hr hlen hl) .nil
      · simp only [Ty.substTys, substTyList_eq_map]
        refine .elem ?_ .nil
        rw [positions, lookup_positionsFrom_map]
        exact congrArg (Option.map _) hτ
      · cases hτ
    · exact .fail
  | .index e i => by
    unfold inferPlace
    refine .given (.step (inferPlace_typed hD Γ fx e) fun P => .step (.known _ _ _) fun σ => ?_)
    split
    · refine .step (infer_typed hD Γ fx _ i) fun oi => .pure ?_
      rintro ρ ⟨⟨⟨-, hP⟩, hσ⟩, -, σi, hi, hf⟩
      have hP : PlaceFits .. := hP
      rw [← hσ] at hP
      exact placeFits_follow hP (.index hi hf .nil)
    · exact .fail
  | .lit .. | .const _ | .list .. | .tuple _ | .use .. | .variant .. | .closure .. | .keyPath .. | .call ..
  | .record .. | .«match» .. | .bind .. | .seq .. | .ite .. | .binary .. | .len _ | .push .. | .forIn .. | .range .. | .assign ..
  | .stop | .hole _ => by unfold inferPlace; exact .fail

end

end Stilt.Inference
