import Stilt.Inference.Cases

/-!
# Patterns in inference: what they give is typed

`Sound.binds`: a pattern that inference takes fits the type that it is matched against, with the
types that inference gives its names, in every instantiation of the unknowns.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope}

theorem Frame.parts?_make {F : Frame} {σ : Ty} {τs : List Ty} (h : F.parts? σ = some τs) :
    σ = F.make τs ∧ τs.length = F.arity := by
  cases F <;> cases σ <;> simp only [Frame.parts?, reduceCtorEq] at h
  · split at h <;> cases h; exact ⟨rfl, ‹_›⟩
  · split at h <;> cases h; rename_i h; exact ⟨by rw [h.1]; rfl, h.2⟩
  · split at h <;> cases h; rename_i h; exact ⟨by rw [h.1]; rfl, h.2⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- A type taken apart is the frame's of the parts it gives. -/
theorem Sound.open (F : Frame) (t : Term) (τ : Ty) : Sound D (F.open t τ) fun ρ τs =>
    τ.substTys ρ = (F.make τs).substTys ρ ∧ τs.length = F.arity := by
  refine bind (Sound.resolve τ) (T := fun σ ρ τs => σ.substTys ρ = (F.make τs).substTys ρ ∧ τs.length = F.arity)
    (fun σ => ?_) fun _ _ _ h h' => ⟨h ▸ h'.1, h'.2⟩
  split
  · rename_i τs h
    obtain ⟨rfl, hl⟩ := Frame.parts?_make h
    exact pure fun _ => ⟨rfl, hl⟩
  · refine bind (Sound.kindOf σ) (fun k => ?_) fun _ _ _ _ h => h
    split
    · rename_i x _
      refine bind (Sound.originOf x) (fun o => ?_) fun _ _ _ _ h => h
      refine bind (Sound.freshes o _) (T := fun τs ρ τs' => τs.length = F.arity →
        (Ty.param x).substTys ρ = (F.make τs').substTys ρ ∧ τs'.length = F.arity) (fun τs => ?_) fun _ _ _ h h' => h' h
      refine bind (Sound.same t (.param x) _) (fun _ => pure (P := fun _ a => a = τs) fun _ => rfl) ?_
      rintro ρ _ _ h rfl hl
      exact ⟨h.symm, hl⟩
    · exact .fail

theorem Sound.pairs (t : Term) : ∀ τs σs : List Ty, Sound D (Inference.pairs t τs σs) fun ρ _ =>
    σs.map (Ty.substTys ρ) = τs.map (Ty.substTys ρ)
  | [], [] => by unfold Inference.pairs; exact pure fun _ => rfl
  | [], _ :: _ | _ :: _, [] => by unfold Inference.pairs; exact .fail
  | τ :: τs, σ :: σs => by
    unfold Inference.pairs
    exact bind (Sound.same t τ σ) (fun _ => Sound.pairs t τs σs) fun _ _ _ h h' => by simp [h, h']

theorem Sound.exact {t : Term} {τ δ : Ty} (hδ : ∀ ρ, δ.substTys ρ = δ) :
    Sound D (do Inference.same t τ δ; Pure.pure ([] : List Ty)) fun ρ σs => τ.substTys ρ = δ ∧ σs = [] :=
  bind (Sound.same t τ δ) (fun _ => pure (P := fun _ a => a = []) fun _ => rfl)
    fun ρ _ _ h e => ⟨by rw [← h, hδ], e⟩

mutual

/-- **A pattern that inference takes fits** (patterns.pattern-types): with the types that inference
gives its names, it is a pattern of the type that it is matched against. -/
theorem Sound.binds (hD : D.WellFormed) (t : Term) (n₀ : Nat) (τ : Ty) :
    ∀ p : Pattern, Sound D (Inference.binds (sigs D) t n₀ τ p) fun ρ σs =>
      PatFits D p (τ.substTys ρ) (σs.map (Ty.substTys ρ))
  | .wild => by unfold Inference.binds; exact pure fun _ => .wild
  | .bind x => by unfold Inference.binds; exact pure fun _ => .bind
  | .int n => by
    unfold Inference.binds
    refine .given (.step (.fresh _ _) fun σ => .step (.same t τ σ) fun _ => .step (.later _) fun _ => .pure ?_)
    rintro ρ ⟨⟨-, h⟩, k, hk, hn⟩
    rw [← h, hk]
    exact .int hn
  | .bool b => by unfold Inference.binds; exact (Sound.exact (t := t) (τ := τ) fun _ => rfl).imp fun ρ _ h => by rw [h.1, h.2]; exact .bool
  | .str s => by unfold Inference.binds; exact (Sound.exact (t := t) (τ := τ) fun _ => rfl).imp fun ρ _ h => by rw [h.1, h.2]; exact .str
  | .unit => by unfold Inference.binds; exact (Sound.exact (t := t) (τ := τ) fun _ => rfl).imp fun ρ _ h => by rw [h.1, h.2]; exact .unit
  | .tuple ps => by
    unfold Inference.binds
    refine bind (Sound.open _ t τ) (fun τs => Sound.bindsAll hD t n₀ τs ps) fun ρ τs σs h h' => ?_
    rw [h.1, Frame.make, Ty.substTys, substTyList_eq_map]
    exact .tuple h'
  | .record R fs => by
    unfold Inference.binds
    split
    · rename_i r hr
      split
      · rename_i hn
        refine bind (Sound.open _ t τ) (fun τs => Sound.bindsFields hD t n₀ (r.fieldsAt τs) fs) fun ρ τs σs h h' => ?_
        rw [h.1, Frame.make, Ty.substTys, substTyList_eq_map]
        refine .record hr (by simpa [Frame.arity] using h.2) hn ?_
        rwa [hD.fieldsAt_substTys ρ hr h.2] at h'
      · exact .fail
    · exact .fail
  | .variant T C ps => by
    unfold Inference.binds
    split
    · rename_i v hv
      refine .given (.step (.open _ t τ) fun τs => ?_)
      split
      · rename_i σs hC
        refine (Sound.bindsAll hD t n₀ σs ps).imp fun ρ σs' h' h => ?_
        obtain ⟨-, h, hl⟩ := h
        rw [h, Frame.make, Ty.substTys, substTyList_eq_map]
        exact .variant hv (by simpa [Frame.arity] using hl) (hD.lookup_ctorsAt_substTys ρ hv hl hC) h'
      · exact .fail
    · exact .fail
  | .or p q => by
    unfold Inference.binds
    split
    · rename_i hb
      refine .given (.step (Sound.binds hD t n₀ τ p) fun σs => .step (Sound.binds hD t n₀ τ q) fun σs' =>
        .step (.pairs t σs σs') fun _ => .pure ?_)
      rintro ρ ⟨⟨⟨-, hp⟩, hq⟩, he⟩
      exact .or hp (he ▸ hq) hb
    · exact .fail
  | .list ps r => by
    unfold Inference.binds
    refine .given (.step (.open _ t τ) fun τs => .step (Sound.bindsAll hD t n₀ _ ps) fun σs => .pure ?_)
    rintro ρ ⟨⟨-, h, -⟩, h'⟩
    rw [h, Frame.make, Ty.substTys]
    rw [List.map_replicate] at h'
    have := PatFits.list (r := r) h'
    simpa [Ty.substTys, Function.comp_def] using this
  | .const .. => by unfold Inference.binds; exact .fail

theorem Sound.bindsAll (hD : D.WellFormed) (t : Term) (n₀ : Nat) :
    ∀ (τs : List Ty) (ps : List Pattern), Sound D (Inference.bindsAll (sigs D) t n₀ τs ps) fun ρ σs =>
      PatsFit D ps (τs.map (Ty.substTys ρ)) (σs.map (Ty.substTys ρ))
  | [], [] => by unfold Inference.bindsAll; exact pure fun _ => .nil
  | [], _ :: _ | _ :: _, [] => by unfold Inference.bindsAll; exact .fail
  | τ :: τs, p :: ps => by
    unfold Inference.bindsAll
    refine .given (.step (Sound.binds hD t n₀ τ p) fun σs => .step (Sound.bindsAll hD t n₀ τs ps) fun σs' => .pure ?_)
    rintro ρ ⟨⟨-, h⟩, h'⟩
    rw [List.map_append]
    exact .cons h h'

theorem Sound.bindsFields (hD : D.WellFormed) (t : Term) (n₀ : Nat) (declared : List (Name × Ty)) :
    ∀ fs : List (Name × Pattern), Sound D (Inference.bindsFields (sigs D) t n₀ declared fs) fun ρ σs =>
      FieldPatsFit D (declared.map (Prod.map id (Ty.substTys ρ))) fs (σs.map (Ty.substTys ρ))
  | [] => by unfold Inference.bindsFields; exact pure fun _ => .nil
  | (f, p) :: fs => by
    unfold Inference.bindsFields
    split
    · rename_i τ hl
      refine .given (.step (Sound.binds hD t n₀ τ p) fun σs => .step (Sound.bindsFields hD t n₀ declared fs)
        fun σs' => .pure ?_)
      rintro ρ ⟨⟨-, h⟩, h'⟩
      rw [List.map_append]
      exact .cons (by rw [lookup_map_snd, hl]; rfl) h h'
    · exact .fail

end

/-! ## Record literals -/

theorem fieldTypes_length {declared : List (Name × Ty)} : ∀ {fs : List Name} {τs : List Ty},
    fieldTypes declared fs = some τs → τs.length = fs.length
  | [], _, h => by cases h; rfl
  | f :: fs, _, h => by
    unfold fieldTypes at h
    split at h
    · rename_i hs; cases h; exact congrArg Nat.succ (fieldTypes_length hs)
    · cases h

/-- Expressions that fit the types of the fields they are given to are the record's fields. -/
theorem fieldsFit {Γ : Ctx} {fx : Effects} {declared declared' : List (Name × Ty)} {ρ : TySubst}
    (hd : declared.map (Prod.map id (Ty.substTys ρ)) = declared') : ∀ {fs : List Name} {τs : List Ty} {es : List Expr},
      fieldTypes declared fs = some τs → ExprsFit D scope Γ fx es (τs.map (Ty.substTys ρ)) →
        FieldsFit D scope Γ fx (fs.zip es) declared'
  | [], _, _, h, _ => by cases h; exact .nil
  | f :: fs, _, es, h, he => by
    unfold fieldTypes at h
    split at h
    · rename_i τ τs hl hs
      cases h
      cases he with
      | cons ht hf he =>
        exact .cons (by rw [← hd, lookup_map_snd, hl]; rfl) ht hf (fieldsFit hd hs he)
    · cases h

/-! ## Arms -/

/-- What `inferArms` gives of arms fits: they are arms of a match on a `σ` that has the type they are
given, and they cover the same values as the ones written. -/
def ArmsOut.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (σ : Ty) (h : Option Ty)
    (as : Arms) (ρ : TySubst) (os : ArmsOut) : Prop :=
  armRows (os.arms ρ) = as.rows ∧
    ArmsFit D scope (Γ.substTys ρ) (fx ρ) (os.arms ρ) (σ.substTys ρ) ((os.type.getD .never).substTys ρ) ∧
    ∀ τ, h = some τ → os.type = some τ

/-- A body fits the type of the arms, that of the body itself where it is the first. -/
theorem body_fits {Γ : Ctx} {fx : TySubst → Effects} {h h' : Option Ty} {o : Out} {os : ArmsOut} {ρ : TySubst}
    (ho : o.Typed D scope Γ fx h ρ)
    (hj : h' = h ∧ h.isSome ∨ h = none ∧ (h' = some o.type ∨ h' = none ∧ o.type.substTys ρ = .never))
    (hs : ∀ τ, h' = some τ → os.type = some τ) :
    (∃ δ, HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) δ ∧ Fits δ ((os.type.getD .never).substTys ρ)) ∧
      ∀ τ, h = some τ → os.type = some τ := by
  obtain ⟨δ, hb, hf⟩ := ho.fits
  rcases hj with ⟨rfl, hi⟩ | ⟨rfl, h | ⟨-, hn⟩⟩
  · obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 hi
    rw [hs τ rfl]
    exact ⟨⟨δ, hb, by rw [ho.1] at hf; exact hf⟩, fun _ h => h ▸ rfl⟩
  · rw [hs _ h]; exact ⟨⟨δ, hb, hf⟩, fun _ h => by cases h⟩
  · rw [hn] at hf
    refine ⟨⟨δ, hb, ?_⟩, fun _ h => by cases h⟩
    cases hf <;> exact .never _

end Stilt.Inference
