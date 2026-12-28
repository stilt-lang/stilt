import Stilt.Inference.Sound
import Stilt.Inference.Typings

/-!
# Inference loses no typing: the steps

A typing of a body gives each unknown a type. Each step of inference keeps every such
instantiation, extended to the unknowns that the step gives (`Complete`), or stops at an
expression whose type isn't known yet.
-/

namespace Stilt.Inference

/-- A name that is no unknown, or is one of those given so far. -/
def Store.Knows (S : Store) (x : Name) : Prop := x ∈ S.names ∨ ∀ n, x ≠ unknown n

/-- A type that names no unknown but those given so far. -/
def Store.Within (S : Store) (τ : Ty) : Prop := ∀ x ∈ τ.params, S.Knows x

/-- Two instantiations that give the unknowns given so far the same types. -/
def Store.Agree (S : Store) (ρ ρ' : TySubst) : Prop :=
  ∀ x, S.Knows x → (Ty.param x).substTys ρ' = (Ty.param x).substTys ρ

/-- An instantiation of the unknowns given so far that agrees with all that inference knows. -/
structure Sol (D : Decls) (S : St) (ρ : TySubst) : Prop where
  ok : S.Ok
  sat : S.store.Sat ρ
  covers : S.store.Covers ρ
  known : ∀ p ∈ S.store.solved, S.store.Within p.2
  later : ∀ ρ', S.store.Agree ρ ρ' → S.later D ρ'

/-- A later state, and an instantiation there that extends the one before. -/
structure Next (S : St) (ρ : TySubst) (S' : St) (ρ' : TySubst) : Prop where
  knows : ∀ x, S.store.Knows x → S'.store.Knows x
  agree : S.store.Agree ρ ρ'

theorem Next.trans {S₁ S₂ S₃ : St} {ρ₁ ρ₂ ρ₃ : TySubst} (h : Next S₁ ρ₁ S₂ ρ₂) (h' : Next S₂ ρ₂ S₃ ρ₃) :
    Next S₁ ρ₁ S₃ ρ₃ :=
  ⟨fun x hx => h'.knows x (h.knows x hx), fun x hx => (h'.agree x (h.knows x hx)).trans (h.agree x hx)⟩

/-- `τ` names no unknown to come, and is `τ'` in the instantiation. -/
def Is (S : St) (ρ : TySubst) (τ τ' : Ty) : Prop := S.store.Within τ ∧ τ.substTys ρ = τ'

/-- `Is`, for each type of a list. -/
def Are (S : St) (ρ : TySubst) (τs τs' : List Ty) : Prop :=
  (∀ τ ∈ τs, S.store.Within τ) ∧ τs.map (Ty.substTys ρ) = τs'

section

variable {D : Decls} {S S' : St} {ρ ρ' : TySubst}

theorem Is.at {τ τ' : Ty} (h : Is S ρ τ τ') (ha : S.store.Agree ρ ρ') : τ.substTys ρ' = τ' :=
  (Ty.subst_congr τ fun x hx => ha x (h.1 x hx)).trans h.2

theorem Is.next {τ τ' : Ty} (h : Is S ρ τ τ') (hn : Next S ρ S' ρ') : Is S' ρ' τ τ' :=
  ⟨fun x hx => hn.knows x (h.1 x hx), h.at hn.agree⟩

theorem Are.at {τs τs' : List Ty} (h : Are S ρ τs τs') (ha : S.store.Agree ρ ρ') :
    τs.map (Ty.substTys ρ') = τs' := by
  rw [← h.2]
  exact List.map_congr_left fun τ hτ => Is.at ⟨h.1 τ hτ, rfl⟩ ha

theorem Are.next {τs τs' : List Ty} (h : Are S ρ τs τs') (hn : Next S ρ S' ρ') : Are S' ρ' τs τs' :=
  ⟨fun τ hτ x hx => hn.knows x (h.1 τ hτ x hx), h.at hn.agree⟩

theorem Are.cons {τ τ' : Ty} {τs τs' : List Ty} (h : Is S ρ τ τ') (hs : Are S ρ τs τs') :
    Are S ρ (τ :: τs) (τ' :: τs') :=
  ⟨by simpa using ⟨h.1, hs.1⟩, by simp [h.2, hs.2]⟩

theorem Are.head {τ τ' : Ty} {τs τs' : List Ty} (h : Are S ρ (τ :: τs) (τ' :: τs')) : Is S ρ τ τ' :=
  ⟨h.1 τ (.head _), (List.cons.inj h.2).1⟩

theorem Are.tail {τ τ' : Ty} {τs τs' : List Ty} (h : Are S ρ (τ :: τs) (τ' :: τs')) : Are S ρ τs τs' :=
  ⟨fun σ hσ => h.1 σ (.tail _ hσ), (List.cons.inj h.2).2⟩

theorem Are.append {τs τs' σs σs' : List Ty} (h : Are S ρ τs τs') (hs : Are S ρ σs σs') :
    Are S ρ (τs ++ σs) (τs' ++ σs') :=
  ⟨fun τ hτ => (List.mem_append.1 hτ).elim (h.1 τ) (hs.1 τ), by simp [h.2, hs.2]⟩

end

/-- The ways in which inference stops at an expression whose type isn't known yet: one whose type
must be, or a key path, whose expected type must be a function's. -/
def Reason.Early : Reason → Prop
  | .unknown _ | .defaulted _ | .noFunction _ => True
  | _ => False

/-- A step that keeps the instantiation `ρ`, extended, and gives a result with the property `P`,
or stops at an expression whose type isn't known yet. -/
def Complete (D : Decls) {α : Type} (m : M α) (S : St) (ρ : TySubst)
    (P : St → TySubst → α → Prop) : Prop :=
  match m S with
  | .ok (a, S') => ∃ ρ', Sol D S' ρ' ∧ Next S ρ S' ρ' ∧ P S' ρ' a
  | .error r => r.Early

namespace Complete

variable {D : Decls} {α β : Type} {S : St} {ρ : TySubst} {P : St → TySubst → α → Prop}

theorem pure {a : α} (hs : Sol D S ρ) (h : P S ρ a) : Complete D (pure a) S ρ P :=
  ⟨ρ, hs, ⟨fun _ h => h, fun _ _ => rfl⟩, h⟩

theorem bind {m : M α} {f : α → M β} {Q : St → TySubst → β → Prop} (hm : Complete D m S ρ P)
    (hf : ∀ a S' ρ', Sol D S' ρ' → Next S ρ S' ρ' → P S' ρ' a → Complete D (f a) S' ρ' Q) :
    Complete D (m >>= f) S ρ Q := by
  unfold Complete at hm ⊢
  simp only [Bind.bind]
  split at hm
  · rename_i a S' he
    obtain ⟨ρ', h₁, h₂, h₃⟩ := hm
    have := hf a S' ρ' h₁ h₂ h₃
    rw [he]
    unfold Complete at this
    simp only
    split at this
    · obtain ⟨ρ'', h₄, h₅, h₆⟩ := this
      exact ⟨ρ'', h₄, h₂.trans h₅, h₆⟩
    · exact this
  · rename_i r he; rw [he]; exact hm

theorem imp {m : M α} {Q : St → TySubst → α → Prop} (hm : Complete D m S ρ P)
    (h : ∀ S' ρ' a, P S' ρ' a → Q S' ρ' a) : Complete D m S ρ Q := by
  unfold Complete at hm ⊢
  split at hm
  · obtain ⟨ρ', h₁, h₂, h₃⟩ := hm; exact ⟨ρ', h₁, h₂, h _ _ _ h₃⟩
  · exact hm

theorem fresh (hs : Sol D S ρ) (p : Nat) {k : Kind} {τ' : Ty} (hk : k.takes τ' = true) :
    Complete D (fresh p k) S ρ fun S' ρ' τ => Is S' ρ' τ τ' := by
  have hnew : unknown S.origins.length ∉ S.store.names := fun h => by
    obtain ⟨i, hi, he⟩ := hs.ok.given _ h
    have := unknown_inj he; omega
  have hne : ∀ x, S.store.Knows x → x ≠ unknown S.origins.length := fun x hx e =>
    hx.elim (fun h => hnew (e ▸ h)) fun h => h _ e
  have hself : ∀ {ρ₀ : TySubst}, (Ty.param (unknown S.origins.length)).substTys
      ((unknown S.origins.length, τ') :: ρ₀) = τ' := by intro ρ₀; simp [Ty.substTys]
  have hag : S.store.Agree ρ ((unknown S.origins.length, τ') :: ρ) := fun x hx => by
    simp [Ty.substTys, List.lookup_cons, beq_false_of_ne (hne x hx)]
  have hmono : ∀ x, S.store.Knows x → Store.Knows
      ⟨(unknown S.origins.length, k) :: S.store.opened, S.store.solved⟩ x := fun x hx =>
    hx.imp (fun h => by simp only [Store.names, Store.decided, List.map_cons, List.cons_append] at h ⊢; exact .tail _ h) id
  have hin : ∀ x ∈ S.store.names, S.store.Knows x := fun x h => .inl h
  refine ⟨(unknown S.origins.length, τ') :: ρ, ⟨(Sound.fresh (D := D) p k S _ _ hs.ok rfl).1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨hmono, hag⟩, ?_, hself⟩
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [hself]; exact hk
    · rw [hag q.1 (hin _ (List.mem_append_left _ (List.mem_map_of_mem hq)))]; exact hs.sat.kinds q hq
  · intro q hq
    rw [hag q.1 (hin _ (List.mem_append_right _ (List.mem_map_of_mem hq))),
      Is.at (S := S) ⟨hs.known q hq, rfl⟩ hag]
    exact hs.sat.types q hq
  · intro x hx
    simp only [Store.names, Store.decided, List.map_cons, List.cons_append, List.mem_cons, not_or] at hx
    rw [List.lookup_cons, beq_false_of_ne hx.1]
    exact hs.covers x hx.2
  · exact fun q hq x hx => hmono x (hs.known q hq x hx)
  · exact fun ρ' h => hs.later ρ' fun x hx => (h x (hmono x hx)).trans (hag x hx)
  · intro x hx
    obtain rfl : x = unknown S.origins.length := by simpa [Ty.params] using hx
    exact .inl (.head _)

theorem freshes (p : Nat) : ∀ {S : St} {ρ : TySubst} (τs' : List Ty), Sol D S ρ →
    Complete D (freshes p τs'.length) S ρ fun S' ρ' τs => Are S' ρ' τs τs'
  | _, _, [], hs => pure hs ⟨by simp, rfl⟩
  | _, _, τ' :: τs', hs =>
    bind (fresh hs p (k := .any) (τ' := τ') rfl) fun _ _ _ hs₁ _ h₁ =>
      bind (freshes p τs' hs₁) fun _ _ _ hs₂ hn₂ h₂ => pure hs₂ (.cons (h₁.next hn₂) h₂)

theorem later (hs : Sol D S ρ) {R : Decls → TySubst → Prop}
    (h : ∀ ρ', S.store.Agree ρ ρ' → R D ρ') : Complete D (later R) S ρ fun _ _ _ => True :=
  ⟨ρ, ⟨⟨hs.ok.store, hs.ok.given⟩, hs.sat, hs.covers, hs.known, fun ρ' ha => ⟨hs.later ρ' ha, h ρ' ha⟩⟩,
    ⟨fun _ h => h, fun _ _ => rfl⟩, trivial⟩

theorem resolve (hs : Sol D S ρ) {τ τ' : Ty} (h : Is S ρ τ τ') :
    Complete D (resolve τ) S ρ fun S' ρ' σ => Is S' ρ' σ τ' ∧ S'.store.Fresh σ := by
  refine ⟨ρ, hs, ⟨fun _ h => h, fun _ _ => rfl⟩, ⟨fun x hx => ?_, (hs.sat.resolve τ).trans h.2⟩,
    hs.ok.store.fresh τ⟩
  obtain ⟨u, hu, hx⟩ := (Ty.mem_params_subst τ).1 hx
  cases hl : S.store.solved.lookup u with
  | none =>
    obtain rfl : x = u := by simpa [Ty.substTys, hl, Ty.params] using hx
    exact h.1 x hu
  | some t => exact hs.known (u, t) (mem_of_lookup hl) x (by simpa [Ty.substTys, hl] using hx)

theorem kindOf (hs : Sol D S ρ) (τ : Ty) :
    Complete D (kindOf τ) S ρ fun S' ρ' k => S' = S ∧ ρ' = ρ ∧ k = (S.store.openAt τ).map Prod.snd :=
  ⟨ρ, hs, ⟨fun _ h => h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩

theorem originOf (hs : Sol D S ρ) (x : Name) : Complete D (originOf x) S ρ fun _ _ _ => True :=
  ⟨ρ, hs, ⟨fun _ h => h, fun _ _ => rfl⟩, trivial⟩

theorem same (hs : Sol D S ρ) (t : Term) {e f τ' : Ty} (he : Is S ρ e τ') (hf : Is S ρ f τ') :
    Complete D (same t e f) S ρ fun _ _ _ => True := by
  unfold Complete Inference.same
  have hu := unify_spec hs.ok.store f e
  cases h : unify S.store f e with
  | none => rw [h] at hu; exact absurd (hf.2.trans he.2.symm) (hu ρ hs.covers hs.sat)
  | some s =>
    rw [h] at hu
    obtain ⟨hok, hnames, hall, hiff⟩ := hu
    have hk : ∀ x, s.Knows x ↔ S.store.Knows x := fun x => or_congr (hnames x) .rfl
    refine ⟨ρ, ⟨⟨hok, fun x hx => hs.ok.given x ((hnames x).1 hx)⟩, (hiff ρ).2 ⟨hs.sat, hf.2.trans he.2.symm⟩,
      fun x hx => hs.covers x fun h => hx ((hnames x).2 h), ?_, fun ρ' h => hs.later ρ' fun x hx => h x ((hk x).2 hx)⟩,
      ⟨fun x hx => (hk x).2 hx, fun _ _ => rfl⟩, trivial⟩
    refine fun p hp x hx => (hk x).2 (hall S.store.Knows hs.known ?_ p hp x hx)
    exact fun x hx => (List.mem_append.1 hx).elim (hf.1 x) (he.1 x)

theorem fits (hs : Sol D S ρ) (t : Term) {e f τ' : Ty} (he : Is S ρ e τ') (hf : Is S ρ f τ') :
    Complete D (fits t e f) S ρ fun _ _ _ => True := by
  refine bind (resolve hs hf) fun σ S₁ ρ₁ hs₁ hn₁ _ => ?_
  split
  · exact pure hs₁ trivial
  · exact same hs₁ t (he.next hn₁) (hf.next hn₁)

/-- A type that isn't open is known by its constructor. -/
theorem known (hs : Sol D S ρ) (t : Term) {τ τ' : Ty} (h : Is S ρ τ τ') :
    Complete D (known true t τ) S ρ fun S' ρ' σ => Is S' ρ' σ τ' ∧ τ'.outer = σ.outer := by
  refine bind (resolve hs h) fun σ S₁ ρ₁ hs₁ _ hσ => ?_
  refine bind (kindOf hs₁ σ) fun k S₂ ρ₂ hs₂ _ hk => ?_
  obtain ⟨rfl, rfl, rfl⟩ := hk
  split
  · rename_i ho
    refine pure hs₂ ⟨hσ.1, ?_⟩
    rw [← hσ.1.2]
    exact outer_subst hs₂.covers hσ.2 (by simpa using ho)
  · trivial
  · trivial
  · trivial

theorem parts? {h : Option Ty} {τ' : Ty} (hs : Sol D S ρ) (hh : ∀ σ, h = some σ → Is S ρ σ τ')
    (of : Ty → Option (List Ty)) : Complete D (parts? h of) S ρ fun S' ρ' hs =>
      hs = [] ∨ ∃ σ, Is S' ρ' σ τ' ∧ of σ = some hs := by
  cases h with
  | none => exact pure hs (.inl rfl)
  | some τ =>
    refine bind (resolve hs (hh τ rfl)) fun σ S₁ ρ₁ hs₁ _ hσ => pure hs₁ ?_
    cases ho : of σ with
    | none => exact .inl rfl
    | some l => exact .inr ⟨σ, hσ.1, ho⟩

theorem sames (t : Term) : ∀ {S : St} {ρ : TySubst} {τs σs L : List Ty}, Sol D S ρ → Are S ρ τs L →
    Are S ρ σs L → Complete D (sames t τs σs) S ρ fun _ _ _ => True
  | _, _, [], _, _, hs, _, _ => by unfold Inference.sames; exact pure hs trivial
  | _, _, _ :: _, [], _, hs, _, _ => by unfold Inference.sames; exact pure hs trivial
  | _, _, τ :: τs, σ :: σs, [], hs, h, _ => by have := h.2; simp at this
  | _, _, τ :: τs, σ :: σs, _ :: _, hs, h, h' => by
    unfold Inference.sames
    exact bind (same hs t h.head h'.head) fun _ _ _ hs₁ hn _ =>
      sames t hs₁ (h.tail.next hn) (h'.tail.next hn)

theorem annotate (t : Term) : ∀ {S : St} {ρ : TySubst} {ps : List (Name × Option Ty)} {σs L : List Ty},
    Sol D S ρ → Are S ρ σs L → Annotated ps L →
      (∀ {S : St} {ρ : TySubst} (σ : Ty), Sol D S ρ → σ ∈ L → Is S ρ σ σ) →
      Complete D (annotate t ps σs) S ρ fun _ _ _ => True
  | _, _, [], _, _, hs, _, _, _ => by unfold Inference.annotate; exact pure hs trivial
  | _, _, (_, some _) :: _, [], _, hs, _, _, _ | _, _, (_, none) :: _, [], _, hs, _, _, _ => by
    unfold Inference.annotate; exact pure hs trivial
  | _, _, _ :: _, σ :: σs, [], hs, h, _, _ => by have := h.2; simp at this
  | _, _, (_, some a) :: ps, σ :: σs, τ' :: L, hs, h, ha, hw => by
    unfold Inference.annotate
    have he : a = τ' := ha.1 a rfl
    exact bind (same hs t (he ▸ hw τ' hs (.head _)) h.head) fun _ _ _ hs₁ hn _ =>
      annotate t hs₁ (h.tail.next hn) ha.2 fun σ hs hσ => hw σ hs (.tail _ hσ)
  | _, _, (_, none) :: ps, σ :: σs, τ' :: L, hs, h, ha, hw => by
    unfold Inference.annotate
    exact annotate t hs h.tail ha.2 fun σ hs hσ => hw σ hs (.tail _ hσ)

theorem common {h : Option Ty} {τ τ' : Ty} (hs : Sol D S ρ) (hh : ∀ σ, h = some σ → Is S ρ σ τ')
    (hτ : Is S ρ τ τ') : Complete D (common h τ) S ρ fun S' ρ' h' => ∀ σ, h' = some σ → Is S' ρ' σ τ' := by
  cases h with
  | some σ => exact pure hs hh
  | none =>
    refine bind (resolve hs hτ) fun σ S₁ ρ₁ hs₁ hn _ => ?_
    split
    · exact pure hs₁ fun _ h => by cases h
    · exact pure hs₁ fun _ h => by cases h; exact hτ.next hn

theorem finish {h : Option Ty} {τ' : Ty} (hs : Sol D S ρ) (hh : ∀ σ, h = some σ → Is S ρ σ τ') (t : Term)
    (o : Out) (ho : Is S ρ o.type τ') : Complete D (finish t h o) S ρ fun S' ρ' o => Is S' ρ' o.type τ' := by
  cases h with
  | none => exact pure hs ho
  | some τ => exact bind (fits hs t (hh τ rfl) ho) fun _ _ _ hs₁ hn _ => pure hs₁ ((hh τ rfl).next hn)

end Complete

end Stilt.Inference
