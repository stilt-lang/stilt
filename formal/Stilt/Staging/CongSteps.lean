import Stilt.Staging.CongSubst
import Stilt.Staging.Static

/-!
# Steps on rewritten code

`Sim S B run run'` says that running code ends as running its rewriting does, or runs out of fuel
first, from every state whose frame holds what is known. Given that of the parts, the lemmas
here give it of each step of the evaluator that runs a list of parts: operands, fields,
arguments, a place's indexes, arms and guards, and a call, whose body may be rewritten too
(`Linked`).
-/

namespace Stilt.Staging

variable (S : Known → Expr → Value → Prop) (B : Known → Expr → Expr → Prop)

/-- Running code ends as running its rewriting does, or runs out of fuel first. -/
def Sim (run run' : Expr → Eval Copy.State Value) : Prop :=
  ∀ σ e e', Cong S B σ e e' → Clear σ e.writes → BelowOn σ (run e) (run' e')

/-- Declarations that differ in the bodies of their functions only, each a rewriting of the
other's, and so each instance of it. -/
structure Linked (D D' : Decls) : Prop where
  declare : ∀ R ws, (Eval.declare D R ws : Eval Copy.State Value) = Eval.declare D' R ws
  method : ∀ t m τ, (Eval.method D t m τ : Eval Copy.State Value) = Eval.method D' t m τ
  control : ∀ f : Value, f.takesControl D = f.takesControl D'
  fn : ∀ f, (D.fn? f = none ∧ D'.fn? f = none) ∨ ∃ d d', D.fn? f = some d ∧ D'.fn? f = some d' ∧
    d.params = d'.params ∧ (∀ ts, d.typeArgs ts = d'.typeArgs ts) ∧ d.rowParams = d'.rowParams ∧
    ∀ s rs, Cong S B [] ((d.body.substTys s).substRows rs) ((d'.body.substTys s).substRows rs)

variable {S B} {run run' : Expr → Eval Copy.State Value} {σ : Known} {wb : WriteBack}

/-- The names of an arm bound to its parts. -/
theorem zip_names {bs : List Name} {us : List Value} (hl : bs.length = us.length) :
    (bs.zip us).map Prod.fst = bs := List.map_fst_zip (Nat.le_of_eq hl)

namespace Sim

/-- What is known of a sub-expression that runs first is known after it. -/
theorem first {α : Type} (hk : KeepsRun run) (h : Sim S B run run') {e e' : Expr}
    (he : Cong S B σ e e') (hσ : Clear σ e.writes) {f f' : Value → Eval Copy.State α}
    (hf : ∀ v, BelowOn σ (f v) (f' v)) : BelowOn σ (run e >>= f) (run' e' >>= f') :=
  .bind hσ (hk e e.writes e.resizes (List.Subset.refl _) (List.Subset.refl _)) (h _ _ _ he hσ) hf

section

variable (hk : KeepsRun run) (h : Sim S B run run')
include hk h

theorem list : ∀ {es es' : List Expr}, CongAll S B σ es es' → Clear σ (exprsWrites es) →
    BelowOn σ (Eval.list run es) (Eval.list run' es')
  | _, _, .nil, _ => .refl _
  | _, _, .cons (es := es) he hes, hσ => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h he h₁ fun _ =>
      .bind h₂ (Eval.Keeps.list hk es (List.Subset.refl _) (List.Subset.refl _)) (list hes h₂)
        fun _ => .refl _

theorem fields : ∀ {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' →
    Clear σ (fieldsWrites fs) → BelowOn σ (Eval.fields run fs) (Eval.fields run' fs')
  | _, _, .nil, _ => .refl _
  | _, _, .cons (fs := fs) he hes, hσ => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h he h₁ fun _ =>
      .bind h₂ (Eval.Keeps.fields hk fs (List.Subset.refl _) (List.Subset.refl _)) (fields hes h₂)
        fun _ => .refl _

theorem path : ∀ {p p' : List Projection}, CongPath S B σ p p' → Clear σ (pathWrites p) →
    BelowOn σ (Eval.path run p) (Eval.path run' p')
  | _, _, .nil, _ => .refl _
  | _, _, .field (p := p) hp, hσ =>
    .bind hσ (Eval.Keeps.path hk p (List.Subset.refl _) (List.Subset.refl _)) (path hp hσ)
      fun _ => .refl _
  | _, _, .index (i := i) (p := p) hi hp, hσ => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact .bind h₁ (Eval.Keeps.bind (hk i i.writes i.resizes (List.Subset.refl _) (List.Subset.refl _))
        fun v _ => Eval.Keeps.asInt v) (first hk h hi h₁ fun _ => .refl _) fun _ =>
      .bind h₂ (Eval.Keeps.path hk p (List.Subset.refl _) (List.Subset.refl _)) (path hp h₂)
        fun _ => .refl _

theorem args : ∀ {as as' : List Arg}, CongArgs S B σ as as' → Clear σ (argsWrites as) →
    BelowOn σ (Eval.args run as) (Eval.args run' as')
  | _, _, .nil, _ => .refl _
  | _, _, .value (as := as) hv he has, hσ => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    refine first hk h he h₁ fun v =>
      .bind h₂ (Eval.Keeps.args hk as (List.Subset.refl _) (List.Subset.refl _)) (args has h₂)
        fun _ => ?_
    rw [hv v]; exact .refl _
  | _, _, .inout (p := p) (as := as) hp has, hσ => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 (hσ.mono (List.subset_cons_self _ _))
    exact .bind h₁ (Eval.Keeps.path hk p (List.Subset.refl _) (List.Subset.refl _)) (path hk h hp h₁)
      fun _ => .bind h₂ (Eval.Keeps.args hk as (List.Subset.refl _) (List.Subset.refl _)) (args has h₂)
        fun _ => .refl _

theorem guarded {bs : List Name} {g g' b b' : Expr} (hg : Cong S B (σ.hide bs) g g')
    (hb : Cong S B (σ.hide bs) b b') (hσg : Clear σ g.writes) (hσb : Clear σ b.writes)
    {next next' : Eval Copy.State Value} (hn : BelowOn σ next next') :
    ∀ ways, BelowOn σ (Eval.guarded (Copy.memoryWith wb) run bs g b next ways)
      (Eval.guarded (Copy.memoryWith wb) run' bs g' b' next' ways)
  | [] => hn
  | us :: ways => by
    simp only [Eval.guarded]
    split
    · rename_i hl
      have hz := zip_names hl
      refine .bind hσg (Eval.Keeps.withVars wb (Eval.Keeps.bind
          (hk g g.writes g.resizes (List.Subset.refl _) (List.Subset.refl _))
          fun v _ => Eval.Keeps.asBool v) _)
        (.withVars _ (by rw [hz]; exact first hk h hg (hσg.hide bs) fun _ => .refl _)) fun t =>
          .ite t (.withVars _ (by rw [hz]; exact h _ _ _ hb (hσb.hide bs)))
            (guarded hg hb hσg hσb hn ways)
    · exact .refl _

theorem select : ∀ {as as' : List Stilt.Arm}, CongArms S B σ as as' → Clear σ (armsWrites as) →
    ∀ v, BelowOn σ (Eval.select (Copy.memoryWith wb) run as v)
      (Eval.select (Copy.memoryWith wb) run' as' v)
  | _, _, .nil, _, _ => .refl _
  | _, _, .cons (q := q) (bs := bs) hg hb has, hσ, v => by
    obtain ⟨h₀₁, h₂⟩ := Clear.append.1 hσ
    obtain ⟨h₀, h₁⟩ := Clear.append.1 h₀₁
    cases hg with
    | none =>
      simp only [Eval.select]
      cases q.matchOn v with
      | none => exact select has h₂ v
      | some us =>
        dsimp only
        split
        · rename_i hl
          exact .withVars _ (by rw [zip_names hl]; exact h _ _ _ hb (h₁.hide bs))
        · exact .refl _
    | some hg =>
      simp only [Eval.select]
      exact guarded hk h hg hb h₀ h₁ (select has h₂ v) _

theorem assign {x : Name} {p p' : List Projection} {e e' : Expr} (hp : CongPath S B σ p p')
    (he : Cong S B σ e e') (h₁ : Clear σ (pathWrites p)) (h₂ : Clear σ e.writes) :
    BelowOn σ (Eval.assign (Copy.memoryWith wb) run x p e)
      (Eval.assign (Copy.memoryWith wb) run' x p' e') :=
  .bind h₁ (Eval.Keeps.path hk p (List.Subset.refl _) (List.Subset.refl _)) (path hk h hp h₁)
    fun _ => first hk h he h₂ fun _ => .refl _

theorem loop {x : Name} {e e' b b' : Expr} (he : Cong S B σ e e')
    (hb : Cong S B (σ.hide [x]) b b') (h₁ : Clear σ e.writes) (h₂ : Clear σ b.writes) :
    BelowOn σ (Eval.loop (Copy.memoryWith wb) run x e b)
      (Eval.loop (Copy.memoryWith wb) run' x e' b') := by
  have hbody : ∀ v, Eval.Keeps b.writes b.resizes (fun _ => True)
      (Eval.withVar (Copy.memoryWith wb) x v (Eval.turn (run b))) := fun v =>
    Eval.Keeps.withVar wb x v (Eval.Keeps.turn
      (hk b b.writes b.resizes (List.Subset.refl _) (List.Subset.refl _)))
  exact .bind h₁ (Eval.Keeps.bind (hk e e.writes e.resizes (List.Subset.refl _) (List.Subset.refl _))
      fun v _ => Eval.Keeps.asList v) (first hk h he h₁ fun _ => .refl _) fun vs =>
    .bind h₂ (Eval.Keeps.forEach hbody vs)
      (.forEach h₂ hbody (fun v => .withVar x v (.turn (h _ _ _ hb (h₂.hide [x])))) vs) fun _ => .refl _

end

/-- A call of one function value, whose body may be rewritten, from any state. -/
theorem callAs {D D' : Decls} (hD : Linked S B D D') (h : Sim S B run run') (control : Bool)
    (f : Value) (passed : List Passed) :
    (Eval.callAs D (Copy.memoryWith wb) run control f passed).Below
      (Eval.callAs D' (Copy.memoryWith wb) run' control f passed) := by
  have hbody : ∀ e e', Cong S B [] e e' → (run e).Below (run' e') := fun e e' he s =>
    h [] e e' he Clear.nil s Holds.nil
  unfold Eval.callAs
  rw [hD.control f]
  split
  · exact Eval.Below.refl _
  · unfold Eval.call
    split
    · exact Eval.Below.invoke _ _ _ _ (hbody _ _ (Cong.refl _ _))
    · rename_i name types rows _
      rcases hD.fn name with ⟨h₁, h₂⟩ | ⟨d, d', h₁, h₂, hp, ht, hr, hb⟩
      · rw [h₁, h₂]; exact Eval.Below.refl _
      · rw [h₁, h₂]
        dsimp only
        rw [← hp, ← ht, ← hr]
        exact Eval.Below.invoke _ _ _ _ (hbody _ _ (hb _ _))
    · exact Eval.Below.refl _

end Sim

end Stilt.Staging
