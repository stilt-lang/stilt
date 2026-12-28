import Stilt.Check.DeclsBasics
import Stilt.Check.ExprTypes

/-!
# Checking traits and their impls

What `Decls.WellFormed` asks of each trait (`TraitDecl.WellFormed`), of each trait impl
(`TraitImpl.Implements`), and of the names of inherent functions beside those of traits
(`Decls.NoNameClashes`), as computations.
-/

namespace Stilt.Check

/-! ## Traits -/

private def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

private theorem isFn_iff {τ : Ty} : isFn τ = true ↔ ∃ ps r ρ, τ = .fn ps r ρ := by
  cases τ <;> simp [isFn]

instance (t : TraitDecl) : Decidable t.WellFormed :=
  decidable_of_iff ((∀ m ∈ t.methods, isFn m.2 = true) ∧ (∀ m ∈ t.methods, m.2.Closed) ∧
    (∀ m ∈ t.methods, m.2.WellFormed t.scope) ∧ (selfParam :: t.params).Nodup)
    ⟨fun h => ⟨fun m hm => isFn_iff.1 (h.1 m hm), h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨fun m hm => isFn_iff.2 (h.functions m hm), h.closed, h.signatures, h.params⟩⟩

/-! ## Impls -/

/-- Whether `d` is the function that an impl gives a trait's method `m` of type `τ`, which is the
trait's at the impl's type and arguments (`TraitImpl.Implements`). -/
private def implFn (m : Name) (τ : Ty) (d : FnDecl) : Bool :=
  d.name == m && d.typeParams.isEmpty && d.rowParams.isEmpty && d.type == τ

/-- Checks that an impl implements its trait (`TraitImpl.Implements`). -/
def implements (D : Decls) (i : TraitImpl) : Checked (i.Implements D) :=
  match ht : D.trait? i.trait with
  | none => .error s!"an impl is for {i.trait}, which is no trait"
  | some t => do
    let what := s!"the impl of {i.trait} for {i.type.name}"
    let ⟨arity⟩ ← Checked.of (i.args.length = t.params.length)
      fun _ => s!"{what} gives another number of arguments than its trait has parameters"
    let ⟨args⟩ ← Checked.each
      (fun a : Ty => a.Closed ∧ ∀ T ∈ a.params, T ∈ i.typeParams.map TypeParam.name)
      (fun _ => s!"{what} gives an argument that names what isn't its parameter") i.args
    let ⟨params⟩ ← Checked.of (i.typeParams.length = D.arity i.type)
      fun _ => s!"{what} has another number of parameters than its type"
    let ⟨plain⟩ ← Checked.each (fun p : TypeParam => p.args = [])
      (fun p => s!"{what} has the parameter {p.name}, whose bound writes arguments") i.typeParams
    let sub := (selfParam, i.selfType) :: t.params.zip i.args
    let ⟨methods⟩ ← Checked.each (fun m : Name × Ty => t.methods.lookup m.1 = some m.2 →
        i.fns.any (implFn m.1 (m.2.substTys sub)) = true)
      (fun m => s!"{what} lacks {m.1} at its trait's type") t.methods
    return ⟨t, ht, arity, args, params, plain, fun m σ hm => by
      obtain ⟨d, hd, h⟩ := List.any_eq_true.1 (methods (m, σ) (lookup_mem hm) hm)
      simp only [implFn, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      exact ⟨d, hd, h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩

/-! ## The structural impls that a type can't have -/

/-- Whether a type may implement the prelude trait `t`, when its components may as `S` says: `true`
where `Decls.ImplStep` holds, and also where it asks for a key type. -/
private def mayStep (D : Decls) (scope : RowScope) (t : PreludeTrait) (S : Ty → Bool) : Ty → Bool
  | .int _ | .bool | .str | .unit | .never => true
  | .float _ => t != .hash
  | .tuple τs => τs.all S
  | .list τ => S τ
  | .record R args => D.structuralAt t (.record R) &&
      (D.record? R).any fun r => (r.fieldsAt args).all fun f => S f.2
  | .variant T args => D.structuralAt t (.variant T) &&
      (D.variant? T).any fun v => (v.ctorsAt args).all fun c => c.2.all S
  | .map κ υ => match t with
    | .eq => S υ
    | .show => S κ && S υ
    | .ord | .hash => false
  | .set κ => match t with
    | .eq => true
    | .show => S κ
    | .ord | .hash => false
  | .param p => scope.types.any fun q => q.name == p && q.bounds.contains t.name
  | .fn .. | .view _ | .shared _ | .value _ => false

private theorem mayStep_of {D : Decls} {scope : RowScope} {t : PreludeTrait} {S : Ty → Prop}
    {S' : Ty → Bool} (hS : ∀ τ, S τ → S' τ = true) :
    ∀ {τ : Ty}, D.ImplStep scope t S τ → mayStep D scope t S' τ = true
  | .int _, _ | .bool, _ | .str, _ | .unit, _ | .never, _ => rfl
  | .float _, h => by simpa [mayStep, Decls.ImplStep] using h
  | .tuple _, h => List.all_eq_true.2 fun τ hτ => hS τ (h τ hτ)
  | .list _, h => hS _ h
  | .record .., ⟨hn, r, hr, _, hf⟩ => by
    simp only [mayStep, hn, hr, Option.any_some, Bool.true_and, List.all_eq_true]
    exact fun f hf' => hS _ (hf f hf')
  | .variant .., ⟨hn, v, hv, _, hc⟩ => by
    simp only [mayStep, hn, hv, Option.any_some, Bool.true_and, List.all_eq_true]
    exact fun c hc' τ hτ => hS _ (hc c hc' τ hτ)
  | .map κ υ, h => by
    cases t
    · exact hS _ h.2.2
    · exact h.elim
    · simp only [mayStep, Bool.and_eq_true]; exact ⟨hS _ h.1, hS _ h.2⟩
    · exact h.elim
  | .set κ, h => by
    cases t
    · rfl
    · exact h.elim
    · exact hS _ h
    · exact h.elim
  | .param _, ⟨q, hq, hn, hb⟩ =>
    List.any_eq_true.2 ⟨q, hq, by simp [hn, hb]⟩

/-- Whether a type may implement `t`, as far as `n` steps into its components tell: a type met
again on the way there says no more. -/
private def mayImplement (D : Decls) (scope : RowScope) (t : PreludeTrait) :
    Nat → List Ty → Ty → Bool
  | 0, _, _ => true
  | n + 1, seen, τ => seen.contains τ || mayStep D scope t (mayImplement D scope t n (τ :: seen)) τ

private theorem mayImplement_of {D : Decls} {scope : RowScope} {t : PreludeTrait} :
    ∀ (n : Nat) (seen : List Ty) (τ : Ty), D.Implements scope t τ →
      mayImplement D scope t n seen τ = true
  | 0, _, _, _ => rfl
  | n + 1, seen, τ, h => by
    simp only [mayImplement, Bool.or_eq_true]
    exact .inr (mayStep_of (mayImplement_of n (τ :: seen)) h.step)

/-- How many steps into a type's components `mayImplement` looks. -/
private def depth : Nat := 24

/-- Whether the type `T` may implement `t` through its structural impl. -/
private def mayStructurally (D : Decls) (T : Name) (t : PreludeTrait) : Bool :=
  (D.ownType? T).any fun τps => mayImplement D
    ⟨[], fun _ _ => False, fun _ _ => False, τps.2.map (⟨·, [t.name], [], [], none⟩)⟩ t depth [] τps.1

private def preludeTraits : List PreludeTrait := [.eq, .ord, .show, .hash]

/-- Checks that no inherent function has the name of a function of a trait that its type implements
(`Decls.NoNameClashes`). A type whose structural impl isn't ruled out in a few steps counts as one
that has it. -/
def nameClashes (D : Decls) : Checked D.NoNameClashes := do
  let ⟨h⟩ ← Checked.each (fun i : ImplDecl => ∀ d ∈ i.fns,
      (∀ ti ∈ D.traitImpls, D.headOf? i.type = some ti.type → d.name ∉ D.traitFns ti.trait) ∧
        ∀ t ∈ preludeTraits, d.name ∈ t.fns → mayStructurally D i.type t = false)
    (fun i => s!"a function of {i.type} has the name of a function of a trait that it implements")
    D.impls
  return ⟨fun i hi d hd => ⟨(h i hi d hd).1, fun t ⟨τ, ps, ho, himp⟩ hn => by
    have hf := (h i hi d hd).2 t (by cases t <;> simp [preludeTraits]) hn
    simp only [mayStructurally, ho, Option.any_some] at hf
    rw [mayImplement_of depth [] τ himp] at hf
    cases hf⟩⟩

end Stilt.Check
