import Stilt.Soundness.Theorem

/-!
# A `catch` with nothing to catch

`try … catch` whose operand raises nothing has the error type `Never`, and a compiler warns that
the `try` marks nothing (W0500, effects.empty-try). This file proves that the warning is right:
such an expression runs as its operand does, whatever its arms are, so they can be taken out
(`catch_never`). The proof is type soundness: an error would be a value of `Never`, which has
none. It holds inside a `with` too, where the operand may stop at an operation and go on once a
handler resumes it. With any other error type the arm can run (`catch_runs`).
-/

namespace Stilt

variable {D : Decls} {α : Type}

/-- Two runs that no well-typed program tells apart: they end alike, and where they stop at an
operation it is the same one, in the same state, and what follows is alike for each answer that a
handler can give, a value of the operation's type or an error of its row's. -/
inductive Outcome.Alike (D : Decls) (X : Exits) :
    Outcome Copy.State α → Outcome Copy.State α → Prop
  | refl (o) : Outcome.Alike D X o o
  | performed {op v γ k k' τ ρ} : X.performs op τ ρ →
      (∀ w x, w.Typed D op ρ → World.Typed D x → Outcome.Alike D X (k w x) (k' w x)) →
      Outcome.Alike D X (.performed op v γ k) (.performed op v γ k')

/-- A sound run whose exits allow no error is what it is with a `catch` around it. -/
theorem Outcome.Ok.handle_alike {Γ : Ctx} {η : REnv} {X : Exits} {P : α → Prop}
    (none : ∀ F ∈ X.raises, ∀ e, ¬Value.Typed D e F)
    (h : Value → Copy.State → Outcome Copy.State α) :
    ∀ {o : Outcome Copy.State α}, o.Ok D Γ η X P → Outcome.Alike D X (o.handle h) o
  | .done _ _, _ | .jumped _ _, _ | .ended _ _, _ | .outOfFuel, _ => .refl _
  | .raised e _, ⟨⟨F, hF, he⟩, _⟩ => absurd he (none F hF e)
  | .performed _ _ _ _, ⟨⟨_, _, hop, _, hk⟩, _⟩ =>
    .performed hop fun w x hw hx => Outcome.Ok.handle_alike none h (hk w x hw hx)

/-- `try e catch x => h`, where `e` raises nothing, runs as `e`: its arm never runs
(effects.empty-try).

Missing from effects.empty-try: how the compiler finds that the error type is `Never`, and the
warnings W0301 and W0501 that such an arm doesn't get. -/
theorem catch_never (hD : D.Typed) {scope : RowScope} {Γ : Ctx} {fx : Effects} {e h : Expr}
    {x : Name} {τ σ : Ty}
    (he : HasType D scope Γ
      ⟨fx.row.withRaise .never, true, true, fx.result, fx.breaks, fx.continues⟩ e σ)
    {η : REnv} (hη : η.Respects scope) (n : Nat) {γ : Copy.State} (hγ : State.Typed D γ Γ η) :
    Outcome.Alike D
      (Effects.exits D η
        ⟨fx.row.withRaise .never, true, true, fx.result, fx.breaks, fx.continues⟩)
      (eval D Copy.memory (n + 1) (.tryCatch e .never x h τ) γ)
      (eval D Copy.memory n e γ) := by
  have ok := hD.sound n he hη [] γ hγ
  rw [Expr.substRows_nil] at ok
  refine Outcome.Ok.handle_alike (fun F hF v hv => ?_) _ ok
  unfold Effects.exits at hF
  rw [Effects.raises_catch, List.mem_singleton] at hF
  subst hF
  exact hv.not_never

/-- So where the operand performs no operation, the two runs are equal. -/
theorem Outcome.Alike.eq_of_returns {X : Exits} {o o' : Outcome Copy.State α}
    (h : Outcome.Alike D X o o') (hp : ∀ op τ ρ, ¬X.performs op τ ρ) : o = o' := by
  cases h with
  | refl => rfl
  | performed hop _ => exact absurd hop (hp _ _ _)

/-- An operand that raises an integer runs the arm: with a type other than `Never`, the `catch`
isn't its operand. -/
theorem catch_runs (n : Nat) (γ : Copy.State) :
    let e : Expr := .raise (.int 1)
    eval D Copy.memory (n + 3) (.tryCatch e .i64 "x" (.int 2) .i64) γ ≠
      eval D Copy.memory (n + 2) e γ := by
  intro e h
  have raised : eval D Copy.memory (n + 2) e γ = .raised (.int 1) γ := rfl
  have caught : eval D Copy.memory (n + 3) (.tryCatch e .i64 "x" (.int 2) .i64) γ =
      (eval D Copy.memory (n + 2) e γ).handle fun err =>
        Eval.withVar Copy.memory "x" err (eval D Copy.memory (n + 2) (.int 2)) := rfl
  rw [caught, raised] at h
  exact Bool.false_ne_true (congrArg (fun o : Outcome Copy.State Value => match o with
    | .raised _ _ => true
    | _ => false) h)

end Stilt
