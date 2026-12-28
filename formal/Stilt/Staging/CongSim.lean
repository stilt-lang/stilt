import Stilt.Staging.CongSteps

/-!
# Rewritten code runs as it did

`Sim.step`: when running the parts of code ends as running their rewritings does, so does
running the code with one more step, case by case on the expression. A rewriting by `B` is the
one case left to whoever gives `B`, so the same proof serves for a rewriting and for its
reverse.
-/

namespace Stilt.Staging

variable {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop} {D D' : Decls}
  {wb : WriteBack} {n m : Nat}

/-- A known initializer ends with its value, or runs out of fuel, and changes nothing. -/
def SettlesIn (S : Known → Expr → Value → Prop) (run : Expr → Eval Copy.State Value) : Prop :=
  ∀ σ i v, S σ i v → Clear σ i.writes → ∀ s : Copy.State, Holds σ s.1 → (run i s).Below (.done v s)

theorem below_done {α : Type} {o : Outcome Copy.State α} {v : α} {s : Copy.State}
    (h : o.Below (.done v s)) : o = .outOfFuel ∨ o = .done v s := by
  cases o with
  | outOfFuel => exact .inl rfl
  | performed => exact h.elim
  | _ => exact .inr (show _ = _ from h).symm

open Sim in
/-- One more step on rewritten code. -/
theorem Sim.step (hD : Linked S B D D') (h : Sim S B (eval D (Copy.memoryWith wb) n)
      (eval D' (Copy.memoryWith wb) m)) (hS : SettlesIn S (eval D (Copy.memoryWith wb) n))
    (hB : ∀ σ e e', B σ e e' → Clear σ e.writes →
      BelowOn σ (eval D (Copy.memoryWith wb) (n + 1) e) (eval D' (Copy.memoryWith wb) (m + 1) e')) :
    Sim S B (eval D (Copy.memoryWith wb) (n + 1)) (eval D' (Copy.memoryWith wb) (m + 1)) := by
  have hk : KeepsRun (eval D (Copy.memoryWith wb) n) := eval_keeps D wb n
  intro σ e e' he hσ
  cases he with
  | base he => exact hB σ e e' he hσ
  | leaf hl =>
    cases e <;> first | exact Bool.noConfusion hl | exact .refl _ | skip
    case method t m τ =>
      show BelowOn σ (Eval.method D t m τ) (Eval.method D' t m τ)
      rw [hD.method]; exact .refl _
  | form he => exact h _ _ _ he hσ
  | record hfs =>
    refine .bind hσ (Eval.Keeps.fields hk _ (List.Subset.refl _) (List.Subset.refl _))
      (fields hk h hfs hσ) fun ws => ?_
    rw [hD.declare]; exact .refl _
  | variant hes | list hes | op hes | view hes =>
    exact .bind hσ (Eval.Keeps.list hk _ (List.Subset.refl _) (List.Subset.refl _))
      (Sim.list hk h hes hσ) fun _ => .refl _
  | field he => exact first hk h he hσ fun _ => .refl _
  | index he hi =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    refine first hk h he h₁ fun _ => ?_
    exact .bind h₂ (Eval.Keeps.bind (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _))
      fun v _ => Eval.Keeps.asInt v) (first hk h hi h₂ fun _ => .refl _) fun _ => .refl _
  | call hf has =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h hf h₁ fun f =>
      .bind h₂ (Eval.Keeps.args hk _ (List.Subset.refl _) (List.Subset.refl _)) (args hk h has h₂)
        fun passed => .of_below (callAs hD h false f passed)
  | letIn hi hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h hi h₁ fun v => .withInit _ _ _ v (h _ _ _ hb (h₂.hide _))
  | varIn hi hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h hi h₁ fun v => .withInit _ _ _ v (h _ _ _ hb (h₂.hide _))
  | @letKnown _ x τ i v b b' hs hi hx _ hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    intro s hfr
    have hrun := h _ _ _ hi h₁ s hfr
    show ((eval D (Copy.memoryWith wb) n i s).bind _).Below
      ((eval D' (Copy.memoryWith wb) m i s).bind _)
    rcases below_done (hS σ i v hs h₁ s hfr) with ho | ho
    · rw [ho]; trivial
    · rw [ho] at hrun ⊢
      rw [show eval D' (Copy.memoryWith wb) m i s = .done v s from hrun]
      show (Eval.withInit (Copy.memoryWith wb) x i v _ s).Below
        (Eval.withInit (Copy.memoryWith wb) x i v _ s)
      rw [Same.withInit_eq, Same.withInit_eq]
      exact BelowOn.withKnown x v (h _ _ _ hb ((h₂.hide _).cons hx)) s hfr
  | assign hp he =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 (hσ.mono (List.subset_cons_self _ _))
    exact assign hk h hp he h₁ h₂
  | seq ha hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h ha h₁ fun _ => h _ _ _ hb h₂
  | ite hc ha hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    obtain ⟨h₂, h₃⟩ := Clear.append.1 h₂
    exact .bind h₁ (Eval.Keeps.bind (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _))
      fun v _ => Eval.Keeps.asBool v) (first hk h hc h₁ fun _ => .refl _)
      fun t => .ite t (h _ _ _ ha h₂) (h _ _ _ hb h₃)
  | «match» he has =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h he h₁ fun v => select hk h has h₂ v
  | «for» he hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact loop hk h he hb h₁ h₂
  | raise he => exact first hk h he hσ fun _ => .refl _
  | «try» he => exact h _ _ _ he hσ
  | tryCatch he hh =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact .handle h₁ (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _)) (h _ _ _ he h₁)
      fun v => .withVar _ v (h _ _ _ hh (h₂.hide _))
  | «while» hc hb =>
    have hloop := h _ _ _ (.while hc hb) hσ
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact .bind h₁ (Eval.Keeps.bind (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _))
      fun v _ => Eval.Keeps.asBool v) (first hk h hc h₁ fun _ => .refl _) fun t =>
      .ite t (.bind h₂ (Eval.Keeps.turn (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _)))
        (.turn (h _ _ _ hb h₂)) fun g => .ite g hloop (.refl _)) (.refl _)
  | loop hb =>
    have hloop := h _ _ _ (.loop hb) hσ
    exact .bind hσ (Eval.Keeps.turn (hk _ _ _ (List.Subset.refl _) (List.Subset.refl _)))
      (.turn (h _ _ _ hb hσ)) fun g => .ite g hloop (.refl _)
  | «return» he => exact first hk h he hσ fun _ => .refl _
  | perform he => exact first hk h he hσ fun _ => .refl _
  | withH hh hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    exact first hk h hh h₁ fun hv s hfr => Outcome.Below.letGo _ _
      (Outcome.Below.handleWith _ _ _ hv (fun f v s' => callAs hD h _ f [.value v] s')
        (h _ _ _ hb h₂ s hfr))
  | @held _ ns hs b b' hhs hb =>
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    refine .bind h₁ (Eval.Keeps.list hk _ (List.Subset.refl _) (List.Subset.refl _))
      (Sim.list hk h hhs h₁) fun handles => ?_
    refine .bind (W := []) (L := []) (fun _ _ h => by cases h)
      (Eval.Keeps.ofExcept (P := fun _ => True) _ fun _ _ => trivial) (.refl _) fun cells => ?_
    refine .bind (W := []) (L := []) (fun _ _ h => by cases h)
      (Eval.Keeps.bind (P := fun _ => True) (Eval.Keeps.world wb _) fun v _ => Eval.Keeps.asList v)
      (.refl _) fun vs => ?_
    split
    · rename_i hl
      refine .withVars _ ?_
      rw [zip_names hl]
      exact fun s hfr => (h _ _ _ hb (h₂.hide _) s hfr).release _ _
    · exact .refl _

end Stilt.Staging
