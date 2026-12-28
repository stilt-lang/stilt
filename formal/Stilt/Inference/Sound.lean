import Std.Data.String.ToNat
import Stilt.Inference.Infer
import Stilt.Instances.Context
import Stilt.Instances.Patterns
import Stilt.Soundness.Identity

/-!
# What inference gives is typed

Whatever the unknowns of a body are, once they are types that agree with what inference decided
and that meet what the body must meet, the expression that inference gives has the type that it
gives, by the typing rules of the calculus (`infer_hasType`).
-/

namespace Stilt.Inference

/-- An unknown's name tells it from the others. -/
theorem unknown_inj {m n : Nat} (h : unknown m = unknown n) : m = n :=
  Nat.repr_injective ((String.append_right_inj "?").1 h)

/-- What inference keeps true of its state: each unknown has one of the names given so far. -/
structure St.Ok (S : St) : Prop where
  store : S.store.Ok
  given : ∀ x ∈ S.store.names, ∃ i < S.origins.length, x = unknown i

theorem St.start_ok : St.start.Ok :=
  ⟨⟨by simp [St.start], by simp [St.start], by simp [St.start, Store.decided], by simp [St.start]⟩, by simp [St.start, Store.names, Store.decided]⟩

variable {D : Decls} {scope : RowScope}

/-- A step whose result has the property `P` for every instantiation that agrees with the state
after it, each of which agrees with the state before it. -/
def Sound (D : Decls) {α : Type} (m : M α) (P : TySubst → α → Prop) : Prop :=
  ∀ S a S', S.Ok → m S = .ok (a, S') → S'.Ok ∧ ∀ ρ, S'.Holds D ρ → S.Holds D ρ ∧ P ρ a

namespace Sound

variable {α β : Type} {P Q : TySubst → α → Prop}

theorem pure {a : α} (h : ∀ ρ, P ρ a) : Sound D (pure a) P := by
  intro S b S' hS he
  cases he
  exact ⟨hS, fun ρ hρ => ⟨hρ, h ρ⟩⟩

theorem fail {r : Reason} : Sound D (fail r) P := fun _ _ _ _ he => by cases he

theorem bind {m : M α} {f : α → M β} {R : TySubst → β → Prop} {T : α → TySubst → β → Prop}
    (hm : Sound D m P) (hf : ∀ a, Sound D (f a) (T a)) (h : ∀ ρ a b, P ρ a → T a ρ b → R ρ b) :
    Sound D (m >>= f) R := by
  intro S b S'' hS he
  simp only [Bind.bind] at he
  split at he
  · rename_i a S' hm'
    obtain ⟨h₁, h₂⟩ := hm S a S' hS hm'
    obtain ⟨h₃, h₄⟩ := hf a S' b S'' h₁ he
    refine ⟨h₃, fun ρ hρ => ?_⟩
    have h₅ := h₄ ρ hρ
    have h₆ := h₂ ρ h₅.1
    exact ⟨h₆.1, h ρ a b h₆.2 h₅.2⟩
  · cases he

theorem imp {m : M α} (hm : Sound D m P) (h : ∀ ρ a, P ρ a → Q ρ a) : Sound D m Q :=
  fun S a S' hS he => ⟨(hm S a S' hS he).1, fun ρ hρ =>
    ⟨((hm S a S' hS he).2 ρ hρ).1, h ρ a ((hm S a S' hS he).2 ρ hρ).2⟩⟩

theorem fresh (p : Nat) (k : Kind) :
    Sound D (fresh p k) fun ρ τ => k.takes (τ.substTys ρ) = true := by
  intro S a S' hS he
  cases he
  have hnew : unknown S.origins.length ∉ S.store.names := fun h => by
    obtain ⟨i, hi, he⟩ := hS.given _ h
    have := unknown_inj he; omega
  simp only [Store.names, List.mem_append, not_or] at hnew
  refine ⟨⟨⟨?_, ?_, hS.store.once, hS.store.images⟩, ?_⟩, fun ρ hρ => ⟨⟨⟨fun q hq => ?_, hρ.sat.types⟩, hρ.later⟩, ?_⟩⟩
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnew.1, hS.store.nodup⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hnew.2
    · exact hS.store.apart x hx
  · intro x hx
    simp only [Store.names, List.map_cons, List.cons_append, List.mem_cons] at hx
    simp only [List.length_cons]
    rcases hx with rfl | hx
    · exact ⟨_, Nat.lt_succ_self _, rfl⟩
    · obtain ⟨i, hi, h⟩ := hS.given x hx; exact ⟨i, by omega, h⟩
  · exact hρ.sat.kinds q (.tail _ hq)
  · exact hρ.sat.kinds _ (.head _)

theorem freshes (p : Nat) : ∀ n, Sound D (freshes p n) fun _ τs => τs.length = n
  | 0 => pure fun _ => rfl
  | n + 1 => by
    refine bind (fresh p .any) (fun τ => bind (freshes p n)
      (fun τs => pure (P := fun _ r => r = τ :: τs) fun _ => rfl)
        (R := fun _ r => r.length = n + 1) fun _ _ _ h e => by subst e; exact congrArg Nat.succ h) ?_
    exact fun _ _ _ _ h => h

theorem later (R : Decls → TySubst → Prop) : Sound D (later R) fun ρ _ => R D ρ := by
  intro S a S' hS he
  cases he
  exact ⟨⟨hS.store, hS.given⟩, fun ρ hρ => ⟨⟨hρ.sat, hρ.later.1⟩, hρ.later.2⟩⟩

theorem resolve (τ : Ty) : Sound D (resolve τ) fun ρ σ => σ.substTys ρ = τ.substTys ρ := by
  intro S a S' hS he
  cases he
  exact ⟨hS, fun ρ hρ => ⟨hρ, hρ.sat.resolve τ⟩⟩

theorem kindOf (τ : Ty) : Sound D (kindOf τ) fun _ _ => True := by
  intro S a S' hS he
  cases he
  exact ⟨hS, fun ρ hρ => ⟨hρ, trivial⟩⟩

theorem originOf (x : Name) : Sound D (originOf x) fun _ _ => True := by
  intro S a S' hS he
  cases he
  exact ⟨hS, fun ρ hρ => ⟨hρ, trivial⟩⟩

theorem same (t : Term) (expected found : Ty) :
    Sound D (same t expected found) fun ρ _ => found.substTys ρ = expected.substTys ρ := by
  intro S a S' hS he
  unfold Inference.same at he
  have hu := unify_spec hS.store found expected
  split at he
  · rename_i s hs
    cases he
    rw [hs] at hu
    refine ⟨⟨hu.1, fun x hx => hS.given x ((hu.2.1 x).1 hx)⟩, fun ρ hρ => ?_⟩
    have := (hu.2.2.2 ρ).1 hρ.sat
    exact ⟨⟨this.1, hρ.later⟩, this.2⟩
  · cases he

theorem fits (t : Term) (expected found : Ty) :
    Sound D (fits t expected found) fun ρ _ => Fits (found.substTys ρ) (expected.substTys ρ) := by
  refine bind (resolve found) (T := fun σ ρ _ => σ.substTys ρ = found.substTys ρ →
    Fits (found.substTys ρ) (expected.substTys ρ)) (fun σ => ?_) fun _ _ _ h h' => h' h
  split
  · rename_i h
    exact pure fun ρ h' => by rw [← h', h]; exact .never _
  · exact (same t expected found).imp fun ρ _ h _ => h ▸ .refl _

theorem known (st : Bool) (t : Term) (τ : Ty) :
    Sound D (known st t τ) fun ρ σ => σ.substTys ρ = τ.substTys ρ := by
  refine bind (resolve τ) (T := fun σ ρ σ' => σ'.substTys ρ = σ.substTys ρ) (fun σ => ?_)
    fun _ _ _ h h' => h'.trans h
  refine bind (kindOf σ) (T := fun _ ρ σ' => σ'.substTys ρ = σ.substTys ρ) (fun k => ?_)
    fun _ _ _ _ h => h
  have take : ∀ δ : Ty, Sound D (do Inference.same t δ σ; Pure.pure δ)
      fun ρ σ' => σ'.substTys ρ = σ.substTys ρ := fun δ =>
    bind (same t δ σ) (fun _ => pure (P := fun _ σ' => σ' = δ) fun _ => rfl)
      fun _ _ _ h e => e ▸ h.symm
  split
  · exact pure fun _ => rfl
  · exact fail
  · split
    · exact fail
    · exact take _
  · split
    · exact fail
    · exact take _

theorem parts? (h : Option Ty) (of : Ty → Option (List Ty)) :
    Sound D (parts? h of) fun _ _ => True := by
  cases h with
  | none => exact pure fun _ => trivial
  | some τ => exact bind (resolve τ) (fun _ => pure (P := fun _ _ => True) fun _ => trivial) fun _ _ _ _ _ => trivial

theorem sames (t : Term) : ∀ τs σs : List Ty, Sound D (sames t τs σs) fun _ _ => True
  | [], _ | _ :: _, [] => by unfold Inference.sames; exact pure fun _ => trivial
  | τ :: τs, σ :: σs => by
    unfold Inference.sames
    exact bind (same t τ σ) (fun _ => sames t τs σs) fun _ _ _ _ _ => trivial

theorem annotate (t : Term) :
    ∀ (ps : List (Name × Option Ty)) (σs : List Ty), Sound D (annotate t ps σs) fun _ _ => True
  | [], _ => by unfold Inference.annotate; exact pure fun _ => trivial
  | (_, some _) :: _, [] | (_, none) :: _, [] => by unfold Inference.annotate; exact pure fun _ => trivial
  | (_, some τ) :: ps, σ :: σs => by
    unfold Inference.annotate
    exact bind (same t τ σ) (fun _ => annotate t ps σs) fun _ _ _ _ _ => trivial
  | (_, none) :: ps, _ :: σs => by unfold Inference.annotate; exact annotate t ps σs

theorem common (h : Option Ty) (τ : Ty) : Sound D (common h τ) fun ρ h' =>
    h' = h ∧ h.isSome ∨ h = none ∧ (h' = some τ ∨ h' = none ∧ τ.substTys ρ = .never) := by
  cases h with
  | some σ => exact pure fun _ => .inl ⟨rfl, rfl⟩
  | none =>
    refine bind (resolve τ) (T := fun σ ρ h' => σ.substTys ρ = τ.substTys ρ →
      h' = some τ ∨ h' = none ∧ τ.substTys ρ = .never) (fun σ => ?_)
      fun _ _ _ h h' => .inr ⟨rfl, h' h⟩
    split
    · rename_i e
      exact pure fun ρ h => .inr ⟨rfl, by rw [← h, e]; rfl⟩
    · exact pure fun ρ _ => .inl rfl

theorem callee (t : Term) (n : Nat) (row : Row) (τ : Ty) : Sound D (callee t n row τ) fun ρ a =>
    τ.substTys ρ = (Ty.fn a.1 a.2.1 a.2.2).substTys ρ ∧ a.1.length = n ∧ ∀ p ∈ a.1, p.1 = .let := by
  refine bind (resolve τ) (T := fun σ ρ a => σ.substTys ρ = (Ty.fn a.1 a.2.1 a.2.2).substTys ρ ∧
    a.1.length = n ∧ ∀ p ∈ a.1, p.1 = .let) (fun σ => ?_) fun _ _ _ h h' => ⟨h ▸ h'.1, h'.2⟩
  refine bind (kindOf σ) (fun k => ?_) fun _ _ _ _ h => h
  split
  · split
    · rename_i h; exact pure fun _ => ⟨rfl, h⟩
    · exact fail
  · rename_i x
    refine bind (originOf x) (fun o => ?_) fun _ _ _ _ h => h
    refine bind (freshes o n) (T := fun τs ρ a => τs.length = n →
      (Ty.param x).substTys ρ = (Ty.fn a.1 a.2.1 a.2.2).substTys ρ ∧ a.1.length = n ∧ ∀ p ∈ a.1, p.1 = .let)
      (fun τs => ?_) fun _ _ _ h h' => h' h
    refine bind (fresh o .any) (fun r => ?_) fun _ _ _ _ h => h
    refine bind (same t (.param x) _) (fun _ => pure (P := fun _ a => a = (τs.map (.let, ·), r, row)) fun _ => rfl) ?_
    intro ρ _ a h e hn
    subst e
    exact ⟨h.symm, by simpa using hn, by simp⟩
  · exact fail

end Sound

end Stilt.Inference
