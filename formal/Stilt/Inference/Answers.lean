import Stilt.Inference.Principal
import Stilt.Inference.Strict
import Stilt.Inference.Undecided

/-!
# What inference answers of a body

The answer for a whole body, and what the steps prove of it: it is typed, no typing is lost, and an
error is never found where the body has one.
-/

namespace Stilt.Inference

/-- Inference of a body in the context `Γ`, checked against `h` where the body has an expected
type: a function's declared result, or a constant's type (types.inferred-per-body). -/
def body (G : Sigs) (scope : RowScope) (Γ : Ctx) (fx : Effects) (h : Option Ty) (t : Term) :
    Except Reason (Out × St) :=
  infer G scope false Γ (fun _ => fx) h t .start

/-- The answer for a body: its type, once each literal that is still open has its default, the
expressions whose types it leaves undecided, or its first error. -/
inductive Answer where
  | typed (τ : Ty)
  /-- E0312 at each of these positions, and only for a body without another error
  (types.undecided-types). -/
  | undecided (at' : List Nat)
  | error (r : Reason)

def answer (G : Sigs) (scope : RowScope) (Γ : Ctx) (fx : Effects) (h : Option Ty) (t : Term) : Answer :=
  match body G scope Γ fx h t with
  | .error r => .error r
  | .ok (o, S) => if S.undecided = [] then .typed (o.type.substTys S.final) else .undecided S.undecided

/-- A context that a signature gives, whose types name no unknown. -/
def Written (Γ : Ctx) : Prop := ∀ p ∈ Γ, ∀ x ∈ p.2.type.params, ∀ n, x ≠ unknown n

variable {D : Decls} {scope : RowScope} {Γ : Ctx} {fx : Effects}

theorem Written.subst {S : St} {ρ : TySubst} (h : Written Γ) (hS : S.Ok) (hρ : S.store.Covers ρ) :
    Γ.substTys ρ = Γ := by
  have : ∀ p ∈ Γ, Prod.map id (Binding.substTys ρ) p = p := fun ⟨y, τ, m⟩ hp => by
    have := Ty.subst_congr (s := ρ) (t := []) τ fun x hx => by
      have : ρ.lookup x = none := hρ x fun hx' => by
        obtain ⟨n, _, e⟩ := hS.given x hx'; exact h _ hp x hx n e
      simp [Ty.substTys, this]
    simp only [Ty.substTys_nil] at this
    simp [Binding.substTys, this]
  exact (List.map_congr_left this).trans (List.map_id _)

/-- **What inference gives is typed** (types.inferred-per-body). When inference answers a type for
a body and what is left to check holds, such as the range of each literal and the bounds of each
type argument, the body it gives has that type by the typing rules of the calculus, with each
literal that nothing decides at its default type (numbers.literal-defaults). Checked against an
expected type, the body has a type that fits it, which is that type or `Never`
(types.expected-types and declarations.never).

Missing from types.inferred-per-body: the forms that `Term` leaves out, such as a `match`, a record
literal and a trait's method, and rows, which a term holds as effects.inference gives them.

Missing from types.expected-types: a field's type, for the expression that a record literal gives it. -/
theorem body_hasType (hD : D.WellFormed) (hΓ : Written Γ) {h : Option Ty} {t : Term} {o : Out} {S : St}
    (hb : body (sigs D) scope Γ fx h t = .ok (o, S)) (hl : S.later D S.final) :
    (∃ σ, HasType D scope Γ fx (o.expr S.final) σ ∧ Fits σ (o.type.substTys S.final)) ∧
      ∀ τ, h = some τ → o.type = τ := by
  obtain ⟨hS, hs⟩ := infer_typed hD Γ (fun _ => fx) h t St.start o S St.start_ok hb
  have ht := (hs S.final ⟨(St.final_defaults hS).1, hl⟩).2
  have he := hΓ.subst (ρ := S.final) hS (Store.close_covers S.store _)
  refine ⟨?_, fun τ hτ => by subst hτ; exact ht.1⟩
  have := ht.fits
  rwa [he] at this

/-- **No typing is lost.** When some types give a body a type, by rules that have no order and no
unknowns (`Types`), inference gives one of which it is an instance, or answers E0312 at an
expression whose type must be known (types.known-types), which the body decides only later, or
E0324 at a key path whose expected type isn't known to be a function's (expressions.key-paths). The
statement is of a body in which no literal takes its default type before the end
(numbers.literal-defaults). -/
theorem body_principal (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n)
    (hΓ : Written Γ) {h : Option Ty} {t : Term} {τ' : Ty} (ht : Types D scope Γ fx t τ')
    (hh : ∀ σ, h = some σ → σ = τ' ∧ ∀ x ∈ σ.params, ∀ n, x ≠ unknown n)
    (hlit : ∀ t', infer (sigs D) scope true Γ (fun _ => fx) h t .start ≠ .error (.defaulted t')) :
    (∃ t', body (sigs D) scope Γ fx h t = .error (.unknown t') ∨
        body (sigs D) scope Γ fx h t = .error (.noFunction t')) ∨
      ∃ o S ρ, body (sigs D) scope Γ fx h t = .ok (o, S) ∧ S.Holds D ρ ∧ o.type.substTys ρ = τ' := by
  have hs : Sol D St.start [] := ⟨St.start_ok, ⟨by simp [St.start], by simp [St.start]⟩,
    fun _ _ => rfl, by simp [St.start], fun _ _ => trivial⟩
  have hc := infer_complete hD hw t (h := h) ht hs (ρ := [])
    ⟨fun p hp x hx => .inr (hΓ p hp x hx), hΓ.subst hs.ok hs.covers⟩ (fx := fun _ => fx) (fun _ _ => rfl)
    (fun σ hσ => ⟨fun x hx => .inr ((hh σ hσ).2 x hx), by rw [Ty.substTys_nil]; exact (hh σ hσ).1⟩)
  have he : infer (sigs D) scope true Γ (fun _ => fx) h t .start = body (sigs D) scope Γ fx h t := by
    rcases infer_strict (G := sigs D) (scope := scope) Γ (fun _ => fx) h t .start with ⟨t', h'⟩ | h'
    · exact absurd h' (hlit t')
    · exact h'
  unfold Complete at hc
  rw [he] at hc hlit
  split at hc
  · rename_i o S hb
    obtain ⟨ρ, hs, -, -, ho⟩ := hc
    exact .inr ⟨o, S, ρ, hb, ⟨hs.sat, hs.later ρ fun _ _ => rfl⟩, ho⟩
  · rename_i r hb
    cases r with
    | unknown t' => exact .inl ⟨t', .inl hb⟩
    | noFunction t' => exact .inl ⟨t', .inr hb⟩
    | defaulted t' => exact absurd hb (hlit t')
    | _ => exact hc.elim

/-- **An error is one.** Where inference finds an error other than a type that must be known, no
types give the body a type: an expression whose type isn't its expected type (types.mismatch), one
that would have a type that contains itself (types.infinite-types), a field that the type doesn't
have (types.field-access), or an assignment to what isn't a place (modes.places). -/
theorem body_error (hD : D.WellFormed) (hw : ∀ p ∈ scope.types, ∀ n, p.name ≠ unknown n)
    (hΓ : Written Γ) {t : Term} {r : Reason} (hb : body (sigs D) scope Γ fx none t = .error r) (hr : ¬ r.Early)
    (hlit : ∀ t', infer (sigs D) scope true Γ (fun _ => fx) none t .start ≠ .error (.defaulted t')) :
    ∀ τ, ¬ Types D scope Γ fx t τ := by
  intro τ ht
  rcases body_principal hD hw hΓ ht (fun _ h => by cases h) hlit with ⟨t', h | h⟩ | ⟨o, S, ρ, h, -⟩ <;>
    rw [hb] at h <;> cases h
  · exact hr trivial
  · exact hr trivial

/-- A body's types depend on the signatures of the items that it uses, never on another body: two
programs with the same types and the same signatures, whatever the bodies of their functions, give
the same answer for it (types.inferred-per-body). -/
theorem answer_of_signatures {D D' : Decls} (hr : D.records = D'.records) (hv : D.variants = D'.variants)
    (hf : ∀ f, (D.fn? f).map (fun d => (d.typeParams, d.rowParams, d.type)) =
      (D'.fn? f).map fun d => (d.typeParams, d.rowParams, d.type)) (h : Option Ty) (t : Term) :
    answer (sigs D) scope Γ fx h t = answer (sigs D') scope Γ fx h t := by
  have : sigs D = sigs D' := by
    have h₁ : D.record? = D'.record? := by funext R; simp [Decls.record?, hr]
    have h₂ : D.variant? = D'.variant? := by funext T; simp [Decls.variant?, hv]
    have h₃ : ∀ f, (D.fn? f).map (fun d => (⟨d.typeParams, d.rowParams, d.type⟩ : FnSig)) =
        (D'.fn? f).map fun d => ⟨d.typeParams, d.rowParams, d.type⟩ := fun f => by
      have := congrArg (Option.map fun p : List TypeParam × List Name × Ty => (⟨p.1, p.2.1, p.2.2⟩ : FnSig)) (hf f)
      simpa [Option.map_map, Function.comp_def] using this
    simp only [sigs, h₁, h₂, h₃]
  rw [this]

/-! ## Types that must be known -/

/-- What a type that must be known is, from what precedes it: its constructor where that is
decided; the default type of a literal where the type is still a literal's; and E0312 where
nothing is known of it (types.known-types and numbers.literal-defaults).

Missing from types.known-types: a method other than a list's `len` and `push`.

Missing from numbers.literal-defaults: a literal in an interpolation, which stays open. -/
theorem known_answers (t : Term) (τ : Ty) (S : St) :
    known false t τ S = match (S.store.openAt (τ.substTys S.store.solved)).map Prod.snd with
      | none => .ok (τ.substTys S.store.solved, S)
      | some .any => .error (.unknown t)
      | some .int => (same t .i64 (τ.substTys S.store.solved) >>= fun _ => pure .i64) S
      | some .float => (same t (.float .f64) (τ.substTys S.store.solved) >>= fun _ => pure (.float .f64)) S := by
  simp only [known, resolve, kindOf, Bind.bind]
  generalize (S.store.openAt (τ.substTys S.store.solved)).map Prod.snd = k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

end Stilt.Inference
