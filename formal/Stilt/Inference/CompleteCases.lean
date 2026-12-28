import Stilt.Inference.Complete
import Stilt.Inference.Reads

/-!
# Inference loses no typing: the cases

What the hints of an expression's parts are, and the cases of a field access and of a closure,
which a key path shares.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope}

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

/-- An operation that some types give an operator is defined on them. -/
theorem defined_is {S : St} {ρ : TySubst} {o : BinOp} {τ τ' r : Ty} (h : Is S ρ τ τ')
    (ho : OpFits D scope ((o.at? τ').getD .not) [τ', τ'] r) : o.undefinedAt τ = false := by
  have h := h.2
  cases o with
  | compare c => rfl
  | arith o =>
    cases τ <;> first
      | rfl
      | (simp only [Ty.substTys] at h; subst h; cases ho.1)

/-! ## Field accesses -/

theorem Sigs.hasOption_of (h : D.IsOption optionName) : (sigs D).hasOption = true := by
  obtain ⟨-, t, p, ht, hp, hc⟩ := h
  have ht : (sigs D).variant optionName = some t := ht
  simp [Sigs.hasOption, ht, hp, hc]

/-- A type known by its constructor is an `Option` when its instance is one. -/
theorem Is.option {S : St} {ρ : TySubst} {σ τ' : Ty} (h : Is S ρ σ τ'.option) (hs : τ'.option.outer = σ.outer) :
    ∃ τ, σ = τ.option ∧ Is S ρ τ τ' := by
  cases σ <;> simp only [Ty.outer, reduceCtorEq, Ty.variant.injEq] at hs
  obtain ⟨rfl, hs⟩ := hs
  rename_i τs
  match τs, hs with
  | [τ], _ =>
    refine ⟨τ, rfl, fun x hx => h.1 x (by simp [Ty.params, tysParams, hx]), ?_⟩
    have := h.2
    simpa [Ty.substTys, substTyList] using this

theorem option?_option (τ : Ty) : Ty.option? τ.option = some τ := by simp [Ty.option?]

/-- What a read through an `Option` puts in an `Option`, at an instance. -/
theorem Is.inOption {S : St} {ρ : TySubst} {σ τ' : Ty} (h : Is S ρ σ τ') (hs : τ'.outer = σ.outer) :
    Is S ρ (Ty.inOption σ) (Ty.inOption τ') := by
  unfold Ty.inOption
  cases ho : Ty.option? τ' with
  | some U' =>
    rw [Ty.option?_eq ho] at h hs
    obtain ⟨U, rfl, hU⟩ := h.option hs
    rw [option?_option]; exact hU
  | none =>
    cases ho' : Ty.option? σ with
    | none => exact h
    | some U =>
      have := h.2
      rw [Ty.option?_eq ho'] at this
      rw [← this] at ho
      simp [Ty.substTys, substTyList, Ty.option?] at ho

theorem inner_type (f x : Name) (τ : Ty) : (Read.inner f x τ).1 = Ty.inOption τ := by
  unfold Read.inner Ty.inOption; split <;> rename_i h <;> rw [h] <;> rfl

theorem Is.mkOption {S : St} {ρ : TySubst} {τ τ' : Ty} (h : Is S ρ τ τ') : Is S ρ τ.option τ'.option :=
  .mkVariant (.cons h ⟨by simp, rfl⟩)

/-- A field's type, at an instance of the operand's type. -/
theorem fieldOf_is (hD : D.WellFormed) {S : St} {ρ : TySubst} {f : Name} {σ σ' τ' : Ty}
    (h : Is S ρ σ σ' ∧ σ'.outer = σ.outer) (hf : (sigs D).fieldOf f σ' = some τ') :
    ∃ τ, (sigs D).fieldOf f σ = some τ ∧ Is S ρ τ τ' := by
  unfold Sigs.fieldOf at hf
  split at hf
  · rename_i R args
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨hR, hlen⟩ := Option.filter_eq_some_iff.1 hr
    have hlen := of_decide_eq_true hlen
    obtain ⟨args₀, rfl, hargs⟩ := Is.record h
    rw [RecordDecl.lookup_fieldsAt] at hl
    obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.1 hl
    have hdecl := hD.paramsDeclared.fields r (List.mem_of_find?_eq_some hR) _ (mem_of_lookup hφ)
    refine ⟨_, ?_, .zip hdecl (by rw [hargs.length, hlen]) hargs⟩
    simp only [Sigs.fieldOf, hR, Option.filter_some, hargs.length, hlen, decide_true, ↓reduceIte,
      Option.bind_some, RecordDecl.lookup_fieldsAt, hφ, Option.map_some]
    rfl
  · obtain ⟨τs, rfl, hτs⟩ := Is.tuple h
    rw [← hτs.2, positions, lookup_positionsFrom_map] at hf
    obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact ⟨τ, hτ, hτs.1 τ (mem_positionsFrom (mem_of_lookup hτ)), rfl⟩
  · cases hf

/-- An `Option` has no field of its own. -/
theorem fieldOf_noOption {f : Name} {σ τ : Ty} (h : (sigs D).fieldOf f σ = some τ) : Ty.option? σ = none := by
  cases ho : Ty.option? σ with
  | none => rfl
  | some U => rw [Ty.option?_eq ho] at h; cases h

theorem Complete.lift {S : St} {ρ : TySubst} (hs : Sol D S ρ) (t : Term) (f : Name) {r : Read} {τ' : Ty}
    (h : Is S ρ r.type τ') (hw : (Ty.inOption τ').WellFormed scope) :
    Complete D (r.lift scope true t f) S ρ fun S' ρ' r' => Is S' ρ' r'.type (Ty.inOption τ').option := by
  have key : ∀ {S : St} {ρ : TySubst} {U : Ty} (i : TySubst → Expr), Sol D S ρ → Is S ρ U (Ty.inOption τ') →
      Complete D (do
        Inference.later fun _ ρ => (U.substTys ρ).WellFormed scope
        Pure.pure (Read.through U fun ρ b => b.throughOption (U.substTys ρ) "x" (i ρ))) S ρ
        fun S' ρ' r' => Is S' ρ' r'.type (Ty.inOption τ').option := fun i hs h =>
    .bind (.later hs fun ρ' ha => by rw [h.at ha]; exact hw) fun _ _ _ hs₁ hn _ => .pure hs₁ (h.next hn).mkOption
  cases r with
  | through U m =>
    refine .bind (P := fun S' ρ' a => Is S' ρ' a.1 (Ty.inOption τ')) (.pure hs ?_)
      fun ⟨U, i⟩ _ _ hs₁ _ hU => key i hs₁ hU
    have h : Is S ρ U.option τ' := h
    have := h.2
    rw [← this]
    have h' : Is S ρ U (U.substTys ρ) := ⟨fun x hx => h.1 x (by simp [Ty.params, tysParams, hx]), rfl⟩
    simpa [Ty.inOption, Ty.option?, Ty.substTys, substTyList] using h'
  | direct τ =>
    refine .bind (.known hs t h) fun σ S₁ ρ₁ hs₁ hn₁ hσ => ?_
    refine .bind (P := fun S' ρ' a => Is S' ρ' a.1 (Ty.inOption τ')) (.pure hs₁ ?_)
      fun ⟨U, i⟩ _ _ hs₂ _ hU => key i hs₂ hU
    rw [inner_type]
    exact hσ.1.inOption hσ.2

/-- Where the type must be known and names no decided unknown, it is known as it is. -/
theorem Complete.known_fresh {S : St} {ρ : TySubst} (hs : Sol D S ρ) (t : Term) {τ τ' : Ty} (h : Is S ρ τ τ')
    (hf : S.store.Fresh τ) : Complete D (Inference.known true t τ) S ρ fun S' ρ' σ =>
      σ = τ ∧ Is S' ρ' σ τ' ∧ τ'.outer = σ.outer := by
  have hr : Complete D (Inference.resolve τ) S ρ fun S' ρ' σ => σ = τ ∧ Is S' ρ' σ τ' ∧ S'.store.Fresh σ := by
    have e : τ.substTys S.store.solved = τ := by
      have := Ty.subst_congr (s := S.store.solved) (t := []) τ fun x hx => by
        simp [Ty.substTys, lookup_none_of (hf x hx)]
      simpa using this
    exact ⟨ρ, hs, ⟨fun _ h => h, fun _ _ => rfl⟩, e, by rw [e]; exact h, by rw [e]; exact hf⟩
  refine .bind hr fun σ S₁ ρ₁ hs₁ _ hσ => ?_
  refine .bind (.kindOf hs₁ σ) fun k S₂ ρ₂ hs₂ _ hk => ?_
  obtain ⟨rfl, rfl, rfl⟩ := hk
  split
  · rename_i ho
    refine .pure hs₂ ⟨hσ.1, hσ.2.1, ?_⟩
    rw [← hσ.2.1.2]
    exact outer_subst hs₂.covers hσ.2.2 (by simpa using ho)
  · trivial
  · trivial
  · trivial

/-- **A field access loses no typing**, through as many `Option`s as its operand has. -/
theorem Complete.reads (hD : D.WellFormed) (e : Term) {f : Name} {σ' τ' : Ty} (hr : Reads D scope f σ' τ') :
    ∀ {S : St} {ρ : TySubst} {σ : Ty}, Sol D S ρ → Is S ρ σ σ' → S.store.Fresh σ →
      Complete D (Inference.reads (sigs D) scope true e f σ) S ρ fun S' ρ' r => Is S' ρ' r.type τ' := by
  have leaf : ∀ {S : St} {ρ : TySubst} {σ σ' τ' : Ty}, Sol D S ρ → Is S ρ σ σ' → S.store.Fresh σ →
      (∀ V τ, σ = .variant V [τ] → False) → (σ'.outer = σ.outer → (sigs D).fieldOf f σ' = some τ') →
      Complete D (Inference.reads (sigs D) scope true e f σ) S ρ fun S' ρ' r => Is S' ρ' r.type τ' := by
    intro S ρ σ σ' τ' hs h hf hσ hl
    rw [Inference.reads.eq_2 _ _ _ _ _ _ hσ]
    refine .bind (.known_fresh hs e h hf) fun σ₁ S₁ ρ₁ hs₁ _ h₁ => ?_
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨τ, hτ, hi⟩ := fieldOf_is hD h₁ (hl h₁.2)
    rw [hτ]
    exact .pure hs₁ hi
  induction hr with
  | here hl =>
    intro S ρ σ hs h hf
    refine leaf hs h hf (fun V τ e => ?_) fun _ => hl
    rw [← h.2, e] at hl
    cases hl
  | @option σ' τ' hO _ hw ih =>
    intro S ρ σ hs h hf
    by_cases hb : ∃ V a, σ = .variant V [a]
    · obtain ⟨V, a, rfl⟩ := hb
      have h₂ := h.2
      simp only [Ty.substTys, substTyList, Ty.variant.injEq, List.cons.injEq, and_true] at h₂
      obtain ⟨rfl, h₂⟩ := h₂
      unfold Inference.reads
      rw [ite_eq_left ⟨rfl, Sigs.hasOption_of hO⟩]
      have hp : ∀ x, x ∈ a.params → x ∈ (Ty.option a).params := fun x hx => by simp [Ty.params, tysParams, hx]
      exact .bind (ih hs ⟨fun x hx => h.1 x (hp x hx), h₂⟩ fun x hx => hf x (hp x hx))
        fun r _ _ hs₁ _ hr => .lift hs₁ _ f hr hw
    · refine leaf hs h hf (fun V τ e => hb ⟨V, τ, e⟩) fun hsh => ?_
      obtain ⟨a, rfl, -⟩ := h.option hsh
      exact absurd ⟨_, _, rfl⟩ hb

/-! ## Closures -/

/-- **A closure loses no typing** where its body loses none. -/
theorem Complete.closureOf (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n) {Γ Γ' : Ctx}
    {fx : TySubst → Effects} {fx' : Effects} {h : Option Ty} {S : St} {ρ : TySubst} {p q : Nat}
    {ps : List (Name × Option Ty)} {row : Row} {b : Term} {body : List Ty → Ty → M Out} {τs' : List Ty} {r' : Ty}
    (hs : Sol D S ρ) (hΓ : CtxIs S ρ Γ Γ') (hf : FxIs S ρ fx fx')
    (hh : HintIs S ρ h (.fn (τs'.map (.let, ·)) r' row)) (hnd : (ps.map Prod.fst).Nodup) (han : Annotated ps τs')
    (hwf : (Ty.fn (τs'.map (.let, ·)) r' row).WellFormed scope)
    (hb : ∀ τs r (S : St) (ρ : TySubst), Sol D S ρ →
      CtxIs S ρ (Γ.freeze.params (closureParams ps τs)) (Γ'.freeze.params (closureParams ps τs')) →
      FxIs S ρ (bodyFx row fx r) ⟨row, fx'.marked, false, r', false, false⟩ → HintIs S ρ (some r) r' →
      Complete D (body τs r) S ρ fun S' ρ' o => Is S' ρ' o.type r') :
    Complete D (Inference.closureOf scope h p q ps row b body) S ρ fun S' ρ' o =>
      Is S' ρ' o.type (.fn (τs'.map (.let, ·)) r' row) := by
  unfold Inference.closureOf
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
    · unfold Inference.sames; exact .pure hs₃ trivial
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
  refine .bind (hb _ _ _ _ hs₅ ((hΓ.next hn).closure ps hτs₅) (fun ρ' ha => ?_) (.some hr₅))
    fun o S₆ ρ₆ hs₆ hn₆ _ => ?_
  · simp only [bodyFx, hf.next hn ρ' ha, hr₅.at ha]
  have hτs₆ := hτs₅.next hn₆
  have hσ : ∀ {S ρ}, Are S ρ τs τs' → Is S ρ r r' →
      Is S ρ (.fn ((closureParams ps τs).map Param.sig) r row) (.fn (τs'.map (.let, ·)) r' row) := fun h h' => by
    rw [closureParams_let (by rw [h.length, hlen])]; exact .mkFn h h'
  refine .bind (.later hs₆ fun ρ' ha => ?_) fun _ S₇ ρ₇ hs₇ hn₇ _ => ?_
  · rw [(hσ hτs₆ (hr₅.next hn₆)).at ha]; exact hwf
  exact .finish hs₇ (hh.next ((hn.trans hn₆).trans hn₇)) _ _ (hσ (hτs₆.next hn₇) ((hr₅.next hn₆).next hn₇))

end Stilt.Inference
