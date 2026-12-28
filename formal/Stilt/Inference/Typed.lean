import Stilt.Inference.Sound
import Stilt.Positions

/-!
# What inference gives is typed: the induction

`infer_hasType`, by induction on the body.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {strict : Bool}

/-- What `infer` gives of an expression is typed: at its type, or, where an expected type is
given, at one that fits it. -/
def Out.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty)
    (ρ : TySubst) (o : Out) : Prop :=
  match h with
  | none => HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ)
  | some τ => o.type = τ ∧
      ∃ σ, HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) σ ∧ Fits σ (τ.substTys ρ)

/-- What `inferAll` gives of expressions fits their types, which are the expected ones as far as
those go. -/
def Outs.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (hs : List Ty)
    (n : Nat) (ρ : TySubst) (os : Outs) : Prop :=
  ExprsFit D scope (Γ.substTys ρ) (fx ρ) (os.exprs ρ) (os.types.map (Ty.substTys ρ)) ∧
    os.types.length = n ∧ (hs.length ≤ n → os.types.take hs.length = hs)

theorem Outs.Typed.full {Γ : Ctx} {fx : TySubst → Effects} {hs : List Ty} {n : Nat} {ρ : TySubst}
    {os : Outs} (h : os.Typed D scope Γ fx hs n ρ) (hn : hs.length = n) :
    ExprsFit D scope (Γ.substTys ρ) (fx ρ) (os.exprs ρ) (hs.map (Ty.substTys ρ)) := by
  have := h.2.2 (Nat.le_of_eq hn)
  rw [List.take_of_length_le (by rw [h.2.1, hn]; exact Nat.le_refl _)] at this
  exact this ▸ h.1

theorem Out.Typed.fits {Γ : Ctx} {fx : TySubst → Effects} {h : Option Ty} {ρ : TySubst} {o : Out}
    (ho : o.Typed D scope Γ fx h ρ) :
    ∃ σ, HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) σ ∧ Fits σ (o.type.substTys ρ) := by
  cases h with
  | none => exact ⟨_, ho, .refl _⟩
  | some τ => obtain ⟨rfl, h⟩ := ho; exact h

theorem Sound.finish (t : Term) (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty) (o : Out) :
    Sound D (finish t h o) fun ρ o' =>
      HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ) →
        o'.Typed D scope Γ fx h ρ := by
  cases h with
  | none => exact pure fun _ h => h
  | some τ =>
    refine bind (Sound.fits t τ o.type) (fun _ => pure (P := fun _ o' => o' = ⟨o.expr, τ⟩) fun _ => rfl) ?_
    intro ρ _ o' hf e ht
    subst e
    exact ⟨rfl, _, ht, hf⟩

/-- `finish` ends a case whose expression is typed under what the steps before it gave. -/
theorem Sound.ends {t : Term} {Γ : Ctx} {fx : TySubst → Effects} {h : Option Ty} {o : Out}
    {P : TySubst → Prop}
    (hP : ∀ ρ, P ρ → HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ)) :
    Sound D (Inference.finish t h o) fun ρ o' => P ρ → o'.Typed D scope Γ fx h ρ :=
  (Sound.finish t Γ fx h o).imp fun ρ _ h' hp => h' (hP ρ hp)

/-- One step of a case, whose fact the rest of the case may use. -/
theorem Sound.step {α β : Type} {m : M α} {f : α → M β} {P : TySubst → α → Prop}
    {Q : TySubst → Prop} {R : TySubst → β → Prop} (hm : Sound D m P)
    (hf : ∀ a, Sound D (f a) fun ρ b => (Q ρ ∧ P ρ a) → R ρ b) :
    Sound D (m >>= f) fun ρ b => Q ρ → R ρ b :=
  Sound.bind hm hf fun _ _ _ h h' q => h' ⟨q, h⟩

theorem Sound.fails {α : Type} {r : Reason} {P : TySubst → α → Prop} :
    Sound D (Inference.fail r) P := Sound.fail

theorem Sound.given {α : Type} {m : M α} {P : TySubst → α → Prop}
    (h : Sound D m fun ρ a => True → P ρ a) : Sound D m P := h.imp fun _ _ h => h trivial

@[simp] theorem substTys_map (ρ : TySubst) (Γ : Ctx) (x : Name) (τ : Ty) (m : Bool) :
    Ctx.substTys ρ (Γ.bind x ⟨τ, m⟩) = (Γ.substTys ρ).bind x ⟨τ.substTys ρ, m⟩ := rfl

theorem exprsFit_length {Γ : Ctx} {fx : Effects} : ∀ {es : List Expr} {τs : List Ty},
    ExprsFit D scope Γ fx es τs → es.length = τs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ _ h => congrArg Nat.succ (exprsFit_length h)

/-- Arguments for `let` parameters fit when their expressions do. -/
theorem argsFit {Γ : Ctx} {fx : Effects} : ∀ {es : List Expr} {ps : List (Mode × Ty)},
    (∀ p ∈ ps, p.1 = .let) → ExprsFit D scope Γ fx es (ps.map Prod.snd) →
      ArgsFit D scope Γ fx (es.map .value) ps
  | [], [], _, _ => .nil
  | e :: es, (m, τ) :: ps, h, .cons he hf hs => by
    have hm : m = .let := h (m, τ) (.head _)
    exact .value (by simp [hm]) he hf (argsFit (fun p hp => h p (.tail _ hp)) hs)

theorem closureParams_names (ps : List (Name × Option Ty)) (τs : List Ty) (h : τs.length = ps.length) :
    (closureParams ps τs).map Param.name = ps.map Prod.fst := by
  induction ps generalizing τs with
  | nil => rfl
  | cons p ps ih =>
    obtain _ | ⟨τ, τs⟩ := τs
    · cases h
    · simpa [closureParams] using ih τs (by simpa using h)

theorem closureParams_implicit (ps : List (Name × Option Ty)) (τs : List Ty) (ρ : TySubst) :
    ((closureParams ps τs).map (Param.substTys ρ)).all (·.implicit.isNone) = true := by
  induction ps generalizing τs with
  | nil => rfl
  | cons p ps ih =>
    obtain _ | ⟨τ, τs⟩ := τs
    · rfl
    · simpa [closureParams, Param.substTys] using ih τs

theorem closureParams_sig (ps : List Param) (ρ : TySubst) :
    (ps.map (Param.substTys ρ)).map Param.sig = substParamTys ρ (ps.map Param.sig) := by
  rw [substParamTys_eq_map]
  simp [Param.sig, Param.substTys, Function.comp_def]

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
  | .closure p q ps row b => by
    unfold infer
    split
    · rename_i hn
      refine .given (.step (.freshes _ _) fun τs => .step (.fresh _ _) fun r => .step (.parts? _ _) fun hs =>
        .step (.sames _ _ _) fun _ => .step (.annotate _ _ _) fun _ =>
        .step (infer_typed hD _ _ _ b) fun o => .step (.later _) fun _ => .ends ?_)
      rintro ρ ⟨⟨⟨⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, -⟩, -⟩, ho⟩, hw⟩
      obtain ⟨-, σ, hb, hf⟩ := ho
      simp only [Ty.substTys, ← closureParams_sig] at hw ⊢
      refine .closure ?_ (closureParams_implicit ps τs ρ) hw ?_ hf
      · simpa [Param.substTys, Function.comp_def] using (closureParams_names ps τs hlen).symm ▸ hn
      · rwa [Ctx.params_substTys, Ctx.freeze_substTys] at hb
    · exact .fail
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
  | .binary o a b => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none a) fun oa => .step (infer_typed hD Γ fx _ b) fun ob =>
      .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨⟨⟨-, ha⟩, -, σ, hb, hf⟩, ho⟩
    exact .op ho.1 (.cons ha (.refl _) (.cons hb hf .nil)) ho.2.1 ho.2.2.1 (fun h => by rw [ho.2.2.2] at h; cases h)
  | .field e f => by
    unfold infer
    refine .given (.step (infer_typed hD Γ fx none e) fun o => .step (.known _ _ _) fun σ => ?_)
    simp only
    split
    · rename_i τ hτ
      refine .ends ?_
      rintro ρ ⟨⟨-, ho⟩, hσ⟩
      have ho : HasType .. := ho
      rw [← hσ] at ho
      split at hτ
      · obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 hτ
        obtain ⟨hr, hlen⟩ := Option.filter_eq_some_iff.1 hr
        have hlen := of_decide_eq_true hlen
        simp only [Ty.substTys, substTyList_eq_map] at ho
        exact .field ho hr (by simpa using hlen) (hD.lookup_fieldsAt_substTys ρ hr hlen hl)
      · simp only [Ty.substTys, substTyList_eq_map] at ho
        refine .elem ho ?_
        rw [positions, lookup_positionsFrom_map]
        exact congrArg (Option.map _) hτ
      · cases hτ
    · exact .fail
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

end

end Stilt.Inference
