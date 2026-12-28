import Stilt.Soundness.Theorem
import Stilt.Staging.FoldSim
import Stilt.Staging.FoldSubst

/-!
# Folding staged code changes nothing that can be observed

`Folding wb C f p` says that `f` folds each body of the program `p`: it keeps the branch that a
static condition chooses, writes out the turns of a loop over a static list, and keeps the arm
that a static value takes, anywhere in the body, with `C` bounding the static code that the build
ran. `folding_runs` compares the runs of `p` and of the folded program both ways, and
`folding_shows` gives what meta.erasure promises: they return, raise and panic alike, with the
same output and the same standard error, and `folding_diverges` that one goes on for ever when
the other does.

What an annotation may not do follows. A static expression that would panic has no value
(`Static`), so no folding runs it early: the panic happens where the run reaches it, and only
there, as `folding_shows` says of every panic.
-/

namespace Stilt.Staging

/-- A program with each body rewritten. -/
def _root_.Stilt.Program.mapBodies (f : Expr → Expr) (p : Program) : Program :=
  { p with decls := p.decls.mapFns fun d => { d with body := f d.body }, main := f p.main }

theorem Program.mapBodies_fns (f : Expr → Expr) (p : Program) :
    (p.mapBodies f).decls.fns = p.decls.fns.map fun d => { d with body := f d.body } :=
  Decls.fns_mapFns (fun _ _ _ => rfl) p.decls

/-- `f` folds each body of `p`, for a build that found each static value within `C` steps. -/
structure Folding (wb : WriteBack) (C : Nat) (f : Expr → Expr) (p : Program) : Prop where
  fns : ∀ d ∈ p.decls.fns, Cong (KnownInit p.decls wb C)
    (Fold p.decls (p.mapBodies f).decls wb C) [] d.body (f d.body)
  main : Cong (KnownInit p.decls wb C) (Fold p.decls (p.mapBodies f).decls wb C) [] p.main (f p.main)

section

variable {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop} {D D' : Decls}
  {wb : WriteBack} {C : Nat}

theorem Linked.symm (h : Linked S B D D') : Linked S (fun σ e e' => B σ e' e) D' D where
  declare R ws := (h.declare R ws).symm
  method t m τ := (h.method t m τ).symm
  control f := (h.control f).symm
  fn f := (h.fn f).imp (fun h => ⟨h.2, h.1⟩) fun ⟨d, d', h₁, h₂, hp, ht, hr, hb⟩ =>
    ⟨d', d, h₂, h₁, hp.symm, fun ts => (ht ts).symm, hr.symm, fun s rs => (hb s rs).symm⟩

theorem linked_mapFns {f : Expr → Expr} (hT : ∀ s, Stable S B (Expr.substTys s))
    (hR : ∀ s, Stable S B (Expr.substRows s)) (h : ∀ d ∈ D.fns, Cong S B [] d.body (f d.body)) :
    Linked S B D (D.mapFns fun d => { d with body := f d.body }) where
  declare _ _ := rfl
  method t m τ := (Eval.method_mapFns _ D t m τ).symm
  control v := by
    have hfn : ∀ g, (D.mapFns fun d => { d with body := f d.body }).fn? g =
        (D.fn? g).map fun d => { d with body := f d.body } := fun g => by
      simp [Decls.fn?, Decls.fns_mapFns (f := fun d => { d with body := f d.body })
        (fun _ _ _ => rfl), List.find?_map, Function.comp_def]
    cases v <;> simp only [Value.takesControl, hfn]
    cases D.fn? _ <;> rfl
  fn g := by
    have hfn : (D.mapFns fun d => { d with body := f d.body }).fn? g =
        (D.fn? g).map fun d => { d with body := f d.body } := by
      simp [Decls.fn?, Decls.fns_mapFns (f := fun d => { d with body := f d.body })
        (fun _ _ _ => rfl), List.find?_map, Function.comp_def]
    rw [hfn]
    cases hd : D.fn? g with
    | none => exact .inl ⟨rfl, rfl⟩
    | some d =>
      exact .inr ⟨d, _, rfl, rfl, rfl, fun _ => rfl, rfl, fun s rs =>
        ((h d (List.mem_of_find?_eq_some hd)).substTys s (hT s)).substRows rs (hR rs)⟩

/-- **A run of a program is a run of its folding**, given `C + 4` times the fuel. -/
theorem fold_sim (hD : Linked (KnownInit D wb C) (Fold D D' wb C) D D') : ∀ n m,
    (C + 4) * (n + 1) ≤ m → Sim (KnownInit D wb C) (Fold D D' wb C)
      (eval D (Copy.memoryWith wb) n) (eval D' (Copy.memoryWith wb) m)
  | 0, _, _ => fun _ _ _ _ _ _ _ => trivial
  | n + 1, 0, h => absurd h (by rw [Nat.mul_succ]; omega)
  | n + 1, m + 1, h => by
    rw [Nat.mul_succ] at h
    have hC : C + 4 ≤ (C + 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    refine Sim.step hD (fold_sim hD n m (by omega)) (fun σ i v hi _ s hs => ?_) fun σ e e' hf hσ =>
      fold_step (fun m hm => fold_sim hD n m hm) (by omega) (by omega) hf hσ
    have := eval_mono D (Copy.memoryWith wb) (Nat.le_add_right n C) i s
    rwa [hi.1 (n + C) (by omega) s hs] at this

/-- **A run of a folding is a run of the program**, given as much. -/
theorem unfold_sim (hD : Linked (KnownInit D wb C) (Fold D D' wb C) D D') : ∀ n m,
    (C + 4) * (n + 1) ≤ m → Sim (KnownInit D wb C) (fun σ e e' => Fold D D' wb C σ e' e)
      (eval D' (Copy.memoryWith wb) n) (eval D (Copy.memoryWith wb) m)
  | 0, _, _ => fun _ _ _ _ _ _ _ => trivial
  | n + 1, 0, h => absurd h (by rw [Nat.mul_succ]; omega)
  | n + 1, m + 1, h => by
    rw [Nat.mul_succ] at h
    have hC : C + 4 ≤ (C + 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have ih := unfold_sim hD n m (by omega)
    refine Sim.step hD.symm ih (fun σ i v hi hσ s hs => ?_) fun σ e e' hf hσ =>
      unfold_step ih (by omega) hf hσ
    have := ih σ i i (Cong.refl i σ) hσ s hs
    rwa [hi.1 m (by omega) s hs] at this

end

section

variable {wb : WriteBack} {C : Nat} {f : Expr → Expr} {p : Program}

theorem Folding.linked (h : Folding wb C f p) : Linked (KnownInit p.decls wb C)
    (Fold p.decls (p.mapBodies f).decls wb C) p.decls (p.mapBodies f).decls :=
  linked_mapFns (fun s => stable_substTys s C) (fun s => stable_substRows s C) h.fns

/-- **Each run of a program that ends is a run of its folding, and each run of the folding that
ends a run of the program** (meta.erasure), from any world and in either order of write-back,
with the same outcome and the same last state. -/
theorem folding_runs (h : Folding wb C f p) (n : Nat) (x : World) :
    (p.run (Copy.memoryWith wb) ([], x) n ≠ .outOfFuel →
        (p.mapBodies f).run (Copy.memoryWith wb) ([], x) ((C + 4) * (n + 1)) =
          p.run (Copy.memoryWith wb) ([], x) n) ∧
      ((p.mapBodies f).run (Copy.memoryWith wb) ([], x) n ≠ .outOfFuel →
        p.run (Copy.memoryWith wb) ([], x) ((C + 4) * (n + 1)) =
          (p.mapBodies f).run (Copy.memoryWith wb) ([], x) n) :=
  ⟨(fold_sim h.linked n _ (Nat.le_refl _) _ _ _ h.main Clear.nil ([], x) Holds.nil).leaveBody,
    (unfold_sim h.linked n _ (Nat.le_refl _) _ _ _ h.main.symm Clear.nil ([], x) Holds.nil).leaveBody⟩

/-- **Folding changes nothing that can be observed** (meta.erasure): the program returns, raises
or panics with a value, an output and a standard error exactly when its folding does. -/
theorem folding_shows (h : Folding wb C f p) (x : World) {o : Observation × Option Output}
    (ho : o.1 ≠ .outOfFuel) :
    (∃ n, (p.run (Copy.memoryWith wb) ([], x) n).shows = o) ↔
      ∃ n, ((p.mapBodies f).run (Copy.memoryWith wb) ([], x) n).shows = o := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, congrArg Outcome.shows ((folding_runs h n x).1 fun he => ho (by rw [he]; rfl))⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, congrArg Outcome.shows ((folding_runs h n x).2 fun he => ho (by rw [he]; rfl))⟩

/-- The folding goes on for ever exactly when the program does. -/
theorem folding_diverges (h : Folding wb C f p) (x : World) :
    (∀ n, p.run (Copy.memoryWith wb) ([], x) n = .outOfFuel) ↔
      ∀ n, (p.mapBodies f).run (Copy.memoryWith wb) ([], x) n = .outOfFuel :=
  ⟨fun hp n => Classical.byContradiction fun hn => hn ((folding_runs h n x).2 hn ▸ hp _),
    fun hp n => Classical.byContradiction fun hn => hn ((folding_runs h n x).1 hn ▸ hp _)⟩

/-- **The folding of a well-typed program goes wrong nowhere**: a run of it is sound at the
program's types, as each run of the program is. -/
theorem folding_sound (h : Folding .leftToRight C f p) (hp : p.WellTyped) (n : Nat)
    (input : String) : ((p.mapBodies f).runCopy n input).Sound p.decls p.row := by
  by_cases hn : (p.mapBodies f).runCopy n input = .outOfFuel
  · rw [hn]; trivial
  · have := (folding_runs h n (World.start input)).2 hn
    change ((p.mapBodies f).run (Copy.memoryWith .leftToRight) ([], World.start input) n).Sound _ _
    rw [← this]
    exact typeSoundness p _ input hp

end

/-- A build folds a program again and again, since the turns that one folding writes out know
their variable, which the next one reads. -/
inductive Folds (wb : WriteBack) : Program → Program → Prop
  | refl {p : Program} : Folds wb p p
  | step {C : Nat} {f : Expr → Expr} {p q : Program} :
      Folding wb C f p → Folds wb (p.mapBodies f) q → Folds wb p q

/-- However often a build folds a program, nothing that can be observed changes. -/
theorem Folds.shows {wb : WriteBack} {p q : Program} (h : Folds wb p q) (x : World)
    {o : Observation × Option Output} (ho : o.1 ≠ .outOfFuel) :
    (∃ n, (p.run (Copy.memoryWith wb) ([], x) n).shows = o) ↔
      ∃ n, (q.run (Copy.memoryWith wb) ([], x) n).shows = o := by
  induction h with
  | refl => rfl
  | step hf _ ih => exact (folding_shows hf x ho).trans ih

end Stilt.Staging
