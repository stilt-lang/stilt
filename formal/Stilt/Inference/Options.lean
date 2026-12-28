import Stilt.Inference.Answers

/-!
# What reads through an `Option`, and what a dot starts

A field access is the only operation that reads through an `Option`, and what it reads is no place.
A key path is the closure it means, and a dot after a hole asks the hole's type, which nothing
gives.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope}

/-! ## Only fields -/

/-- **No operation but a field access reads through an `Option`** (types.only-fields). An operand
that is an `Option` whatever types the body has, as one of a declared type is, can't be indexed,
measured with a list's `len`, iterated or given to an arithmetic operator or a comparison with
another operand, whatever the type inside. So `o + 1` with `o: Option<i64>` has no type.

Missing from types.only-fields: the methods of `Option` itself, a unary operator, and `==` on two
`Option`s, which their traits decide. -/
theorem only_fields {Γ : Ctx} {fx : Effects} {e : Term} (he : ∀ τ, Types D scope Γ fx e τ → ∃ U, τ = Ty.option U) :
    (∀ i τ, ¬ Types D scope Γ fx (.index e i) τ) ∧ (∀ τ, ¬ Types D scope Γ fx (.len e) τ) ∧
      (∀ x b τ, ¬ Types D scope Γ fx (.forIn x e b) τ) ∧ ∀ o e' τ, ¬ Types D scope Γ fx (.binary o e e') τ := by
  refine ⟨fun i τ h => ?_, fun τ h => ?_, fun x b τ h => ?_, fun o e' τ h => ?_⟩
  · cases h with | index h _ => obtain ⟨U, h⟩ := he _ h; cases h
  · cases h with | len h => obtain ⟨U, h⟩ := he _ h; cases h
  · cases h with | forIn _ h _ => obtain ⟨U, h⟩ := he _ h; cases h
  · cases h with
    | binary h _ ho =>
      obtain ⟨U, rfl⟩ := he _ h
      have hn : o.at? U.option = none := by cases o <;> rfl
      rw [hn] at ho
      cases ho.1

section

variable {G : Sigs} {strict : Bool} {Γ : Ctx} {fx : TySubst → Effects} {S S₁ : St} {e : Term} {U : Ty}

theorem known_option {t : Term} {τ : Ty} (h : τ.substTys S.store.solved = U.option) :
    known strict t τ S = .ok (U.option, S) := by
  simp [known, resolve, kindOf, Bind.bind, h, Store.openAt, Pure.pure]

/-- Inference reports each of those errors at the operation, as it does on a type that is no
`Option`, and never asks what is inside (types.only-fields). -/
theorem only_fields_at {o : Out} (he : infer G scope strict Γ fx none e S = .ok (o, S₁))
    (hU : o.type.substTys S₁.store.solved = U.option) (h : Option Ty) :
    (∀ i, infer G scope strict Γ fx h (.index e i) S = .error (.wrong (.index e i))) ∧
      infer G scope strict Γ fx h (.len e) S = .error (.wrong (.len e)) ∧
      (∀ x b, infer G scope strict Γ fx h (.forIn x e b) S = .error (.wrong (.forIn x e b))) ∧
      ∀ o b, infer G scope strict Γ fx h (.binary (.arith o) e b) S = .error (.wrong (.binary (.arith o) e b)) := by
  refine ⟨fun i => ?_, ?_, fun x b => ?_, fun o b => ?_⟩ <;>
    (unfold infer; simp [Bind.bind, he, known_option hU, fail, resolve, hU, BinOp.undefinedAt])

/-- The field's type must be known where it is read through an `Option`, by its outermost
constructor: a field whose type is still open is E0312 at the access, since whether the read adds a
level of `Option` depends on it (types.option-field-known). -/
theorem lift_open {t : Term} {f x : Name} {τ : Ty}
    (h : S.store.openAt (τ.substTys S.store.solved) = some (x, .any)) :
    (Read.direct τ).lift scope strict t f S = .error (.unknown t) := by
  simp [Read.lift, known, resolve, kindOf, Bind.bind, h, fail]

/-! ## Places -/

/-- **A field read through an `Option` is no place** (types.option-field-not-place): inference stops
there with E0401. -/
theorem option_field_not_place {f : Name} {P : PlaceOut} {r : Read} {S₂ : St}
    (he : inferPlace G scope strict Γ fx e S = .ok (P, S₁)) (hU : P.type.substTys S₁.store.solved = U.option)
    (hr : reads G scope strict e f U.option S₁ = .ok (r, S₂)) :
    inferPlace G scope strict Γ fx (.field e f) S = .error (.notPlace (.field e f)) := by
  unfold inferPlace
  simp [Bind.bind, he, known_option hU, option?_option, hr, fail]

/-- Neither is a field or an element of what is no place, and an assignment to one is that error
(types.option-field-not-place).

Missing from types.option-field-not-place: passing a field read through an `Option` to an `inout`
parameter, and calling on it a method that takes `inout self`. -/
theorem part_not_place {r : Reason} (he : inferPlace G scope strict Γ fx e S = .error r) :
    (∀ f, inferPlace G scope strict Γ fx (.field e f) S = .error r) ∧
      (∀ i, inferPlace G scope strict Γ fx (.index e i) S = .error r) ∧
      ∀ a h, infer G scope strict Γ fx h (.assign e a) S = .error r := by
  refine ⟨fun f => ?_, fun i => ?_, fun a h => ?_⟩
  · unfold inferPlace; simp [Bind.bind, he]
  · unfold inferPlace; simp [Bind.bind, he]
  · unfold infer; simp [Bind.bind, he]

end

/-- A place has one type, which its root's and its declared fields give. -/
theorem PlaceTypes.unique {Γ : Ctx} {fx : Effects} : ∀ {t : Term} {σ τ : Ty}, PlaceTypes D scope Γ fx t σ →
    PlaceTypes D scope Γ fx t τ → σ = τ
  | .var _, _, _, .var h, .var h' => by rw [h] at h'; cases h'; rfl
  | .field .., _, _, .field h hf, .field h' hf' => by
    obtain rfl := h.unique h'; rw [hf] at hf'; cases hf'; rfl
  | .index .., _, _, .index h _, .index h' _ => Ty.list.inj (h.unique h')

/-- No types make a place of a field of an `Option`: an assignment to one has no typing
(types.option-field-not-place). -/
theorem assign_through_option {Γ : Ctx} {fx : Effects} {e a : Term} {f : Name} {U τ : Ty}
    (he : PlaceTypes D scope Γ fx e U.option) : ¬ Types D scope Γ fx (.assign (.field e f) a) τ := by
  intro h
  cases h with
  | assign h _ =>
    cases h with
    | field h hf => obtain rfl := h.unique he; cases hf

/-! ## Key paths -/

variable {G : Sigs} {strict : Bool} {Γ : Ctx} {fx : TySubst → Effects}

/-- **A key path `K` means `|x| xK`** where a function type of one parameter is expected, and is
E0324 anywhere else (expressions.key-paths). So its fields read through an `Option` as those of
`xK` do (types.option-key-paths).

Missing from expressions.key-paths: a call of a method other than a list's `len`. -/
theorem keyPath_means (p q : Nat) (row : Row) (x : Name) (K : List Step) (S : St) (h : Option Ty) :
    (∀ τ σ r row', h = some τ → τ.substTys S.store.solved = .fn [(.let, σ)] r row' →
      infer G scope strict Γ fx h (.key p q row x K) S =
        infer G scope strict Γ fx h (.closure p q [(x, none)] row ((Term.var x).along K)) S) ∧
      ((∀ τ σ r row', h = some τ → τ.substTys S.store.solved ≠ .fn [(.let, σ)] r row') →
        infer G scope strict Γ fx h (.key p q row x K) S = .error (.noFunction (.key p q row x K))) := by
  refine ⟨fun τ σ r row' hh hτ => ?_, fun hn => ?_⟩
  · subst hh
    unfold infer
    simp [Bind.bind, parts?, resolve, Pure.pure, hτ, keyParts]
  · unfold infer
    cases h with
    | none => simp [Bind.bind, parts?, Pure.pure, fail]
    | some τ =>
      have : keyParts (τ.substTys S.store.solved) = none := by
        unfold keyParts
        split
        · rename_i σ r row' hτ; exact absurd hτ (hn τ σ r row' rfl)
        · rfl
      simp [Bind.bind, parts?, resolve, Pure.pure, this, fail]

/-! ## Holes -/

/-- **A dot after a hole asks for the hole's type, which isn't known there**: `?.len()` is E0312 at
the hole, and so is a field or an element of one (types.hole-before-dot and
declarations.typed-holes). -/
theorem hole_before_dot {S : St} (hS : S.Ok) (p : Nat) (h : Option Ty) :
    infer G scope strict Γ fx h (.len (.hole p)) S = .error (.unknown (.hole p)) ∧
      (∀ f, infer G scope strict Γ fx h (.field (.hole p) f) S = .error (.unknown (.hole p))) ∧
      ∀ i, infer G scope strict Γ fx h (.index (.hole p) i) S = .error (.unknown (.hole p)) := by
  have hnew : unknown S.origins.length ∉ S.store.names := fun h => by
    obtain ⟨i, hi, he⟩ := hS.given _ h
    have := unknown_inj he; omega
  simp only [Store.names, List.mem_append, not_or] at hnew
  have hr : (Ty.param (unknown S.origins.length)).substTys S.store.solved = .param (unknown S.origins.length) := by
    simp [Ty.substTys, lookup_none_of hnew.2]
  refine ⟨?_, fun f => ?_, fun i => ?_⟩ <;>
    (unfold infer; unfold infer; simp [Bind.bind, fresh, finish, known, resolve, kindOf, reads, hr, Store.openAt, fail, Pure.pure])

end Stilt.Inference
