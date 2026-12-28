import Stilt.Soundness.Cases
import Stilt.Handling.Sound
import Stilt.Soundness.Holding

/-!
# Performances and handlers

A performance of an operation whose effect the row holds ends as a performance
that the exits allow, on an argument of the operation's type, and its rest,
answered with a value of the operation's result type, ends with that value, or, answered with
an error that the operation raises, raises it, which the row where it stands holds
(handlers.performing-operation, handlers.with and handlers.resuming). A `with` runs its block
with the handler's effect in its row, and handles the block's performances of
that effect by calling the handler's clauses, which a call where the `with` is
may make (handlers.with): `Outcome.Ok.handleWith` does the rest.
-/

namespace Stilt

theorem Row.close_withEffect {η : REnv} {ρ : Row} {E : Name} {x : STy}
    (hx : x ∈ (ρ.withEffect E).close η) : x = .effect E ∨ x ∈ ρ.close η := by
  rcases Row.mem_close.1 hx with h | h | ⟨E', hE', rfl⟩ | h
  · exact .inr (Row.mem_close.2 (.inl h))
  · exact .inr (Row.mem_close.2 (.inr (.inl h)))
  · rcases List.mem_cons.1 hE' with rfl | hE'
    · exact .inl rfl
    · exact .inr (Row.mem_close.2 (.inr (.inr (.inl ⟨E', hE', rfl⟩))))
  · exact .inr (Row.mem_close.2 (.inr (.inr (.inr h))))

/-- An effect that a body's row holds, it performs where the `with` is (handlers.with). -/
theorem Row.close_beyond {η : REnv} {ρ r : Row} {E : Name} (hx : .effect E ∈ ρ.close η) :
    .effect E ∈ (ρ.beyond r).close η := by
  rcases Row.mem_close.1 hx with ⟨E, _, h⟩ | h | h | ⟨p, _, h⟩ | ⟨_, h⟩
  · exact absurd (show (E.close η).IsLabel from h ▸ trivial) (Ty.close_not_label _ E)
  · exact Row.mem_close.2 (.inr (.inl h))
  · exact Row.mem_close.2 (.inr (.inr (.inl h)))
  · exact nomatch h
  · exact nomatch h

/-- What a closed row raises is its own error type. -/
theorem Row.raise_of_close {ρ : Row} {F : STy} (hF : F ∈ ρ.close (fun _ => [])) (hl : ¬ F.IsLabel) :
    ∃ E, ρ.raise = some E ∧ F = E.sem := by
  rcases Row.mem_close.1 hF with h | ⟨_, _, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · exact h
  · exact nomatch h
  · exact absurd trivial hl
  · exact absurd trivial hl
  · exact absurd trivial hl

section

variable {D : Decls}

theorem performsOf_beyond {ρ r : Row} {η : REnv} {op : Operation} {τ ρ' : STy}
    (hne : op ≠ .resume) (h : performsOf D (ρ.close η) op τ ρ') :
    performsOf D ((ρ.beyond r).close η) op τ ρ' := by
  obtain ⟨hm, h'⟩ := (performsOf_of_ne hne).1 h
  exact (performsOf_of_ne hne).2 ⟨Row.close_beyond hm, h'⟩

/-- A `with`'s block raises what the code around it may. -/
theorem Effects.raises_withEffect {η : REnv} {fx : Effects} {E : Name} :
    Exits.Raises D (({ fx with row := fx.row.withEffect E } : Effects).exits D η) (fx.exits D η) := by
  intro e F hF he
  refine ⟨F, ?_, he⟩
  unfold Effects.exits Effects.raises at hF ⊢
  cases hc : fx.catching
  · simp only [hc] at hF ⊢
    rcases Row.close_withEffect hF with rfl | h
    · exact absurd trivial he.not_label
    · exact h
  · simpa [hc, Row.withEffect] using hF

/-- A `with`'s block performs, but for its handler's effect, what the code
around it may. -/
theorem performsOf_withEffect {η : REnv} {ρ : Row} {E : Name} {op : Operation} {τ ρ' : STy}
    (hne : op.effect ≠ E) (h : performsOf D ((ρ.withEffect E).close η) op τ ρ') :
    performsOf D (ρ.close η) op τ ρ' := by
  by_cases hr : op = Operation.resume
  · subst hr
    obtain ⟨B, R, hm, h₁, h₂⟩ := performsOf_resume.1 h
    rcases Row.close_withEffect hm with h' | h'
    · cases h'
    · exact performsOf_resume.2 ⟨B, R, h', h₁, h₂⟩
  · obtain ⟨hm, h''⟩ := (performsOf_of_ne hr).1 h
    rcases Row.close_withEffect hm with h' | h'
    · cases h'
      exact absurd rfl hne
    · exact (performsOf_of_ne hr).2 ⟨h', h''⟩


/-- A closed function type reads as itself, part by part, under every
environment. -/
theorem Ty.Closed.fn_close {A r : Ty} {ρ : Row} (h : (Ty.fn [(.let, A)] r ρ).Closed) (η : REnv) :
    A.close η = A.sem ∧ r.close η = r.sem ∧ ρ.close η = ρ.close (fun _ => []) := by
  have h' := h.close η
  simp only [Ty.sem, Ty.close, closeParams] at h'
  injection h' with h₁ h₂ h₃
  injection h₁ with h₁
  injection h₁ with _ h₁
  exact ⟨h₁, h₂, h₃⟩

/-- The clause of a handler value for an operation of its effect: a closure of
the closed type its record declares for the operation, which raises only what the operation
does (handlers.handler-literals). -/
theorem HandlerFits.clause {scope : RowScope} {fx : Effects} (hD : D.WellFormed)
    {eff : EffectDecl} {R : Name} {r : RecordDecl} {hv : Value} {control : Option Ty} {o : Name}
    {A B : Ty} {r₀ : Row} (heff : eff ∈ D.effects) (hr : D.record? R = some r) (hh : Value.Typed D hv (.record R []))
    (hfits : HandlerFits scope fx eff r.fields control) (ho : eff.ops.lookup o = some (A, B, r₀))
    (η : REnv) :
    ∃ c ρc, hv.clause? o = some c ∧
      Value.Typed D c ((Ty.fn [(.let, A)] (control.getD B) ρc).close η) ∧
      (Ty.fn [(.let, A)] (control.getD B) ρc).Closed ∧
      ρc.resume = control.map (B, ·) ∧ (∀ E, ρc.raise = some E → r₀.raise = some E) ∧
      CallAllowed scope fx (ρc.beyond r₀) ∧
      (control.isSome = true → ρc.raise.isSome = true → D.RaisesInControl) := by
  obtain ⟨ρc, hf, hres, hraise, hcall⟩ := hfits o A B r₀ ho
  obtain ⟨r', fields, rfl, hr', -, hfs⟩ := hh.record_inv
  rw [hr] at hr'
  cases hr'
  obtain ⟨c, hc, hct⟩ := hfs.lookup hf
  rw [List.zip_nil_right, Ty.semAt, STy.substParams_nil] at hct
  have hcl := hD.fieldsClosed _ (Decls.mem_of_record? hr) _ (List.mem_of_lookup hf)
  refine ⟨c, ρc, hc, (hcl.close η).symm ▸ hct, hcl, hres, hraise, hcall, fun h h' => ?_⟩
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 h'
  exact ⟨eff, heff, _, List.mem_of_lookup ho, r, Decls.mem_of_record? hr, _, _, ρc,
    List.mem_of_lookup hf, by simpa [hres] using h, h', (hraise E hE).trans hE.symm⟩

/-- A closed row without a `resume` holds none under any environment. -/
theorem Row.resume_not_mem_closed {ρ : Row} (hres : ρ.resume = none) {B R : Ty} :
    STy.resume B R ∉ ρ.close (fun _ => []) := fun hm => by
  rcases Row.mem_close.1 hm with ⟨E, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨p, hp, _⟩ | ⟨_, h⟩
  · exact absurd (show (E.close fun _ => []).IsLabel from h ▸ trivial) (Ty.close_not_label _ E)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch hres ▸ hp
  · exact nomatch h

/-- The `resume` labels of a closed row: its own. -/
theorem Row.resume_of_close {ρ : Row} {B R : Ty} {a r : Ty}
    (hres : ρ.resume = some (a, r)) (hm : STy.resume B R ∈ ρ.close (fun _ => [])) :
    B = a ∧ R = r := by
  rcases Row.mem_close.1 hm with ⟨E, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨p, hp, h⟩ | ⟨_, h⟩
  · exact absurd (show (E.close fun _ => []).IsLabel from h ▸ trivial) (Ty.close_not_label _ E)
  · exact nomatch h
  · exact nomatch h
  · rw [hres] at hp
    cases hp
    injection h with h₁ h₂
    exact ⟨h₁, h₂⟩
  · exact nomatch h

end

section

variable {D : Decls} {n : Nat} (hs : Sound D n) {scope : RowScope} {η : REnv}
  (hη : η.Respects scope) (θ : RowSubst) {Γ : Ctx} {fx : Effects}
include hs hη

theorem perform_ok {op : Operation} {e : Expr} {A B σ : Ty} {r : Row} (hne : op ≠ .resume)
    (hop : D.operation? op = some (A, B, r)) (hA : A.Ground) (hB : B.Ground) (hr : r.OfOperation)
    (hE : CallAllowed scope fx (r.withEffect op.effect)) (he : HasType D scope Γ fx e σ)
    (hfit : Fits σ A) :
    Eval.Ok D Γ η (fx.exits D η) (fun v => Value.Typed D v (B.close η))
      (eval D Copy.memory (n + 1) ((Expr.perform op e).substRows θ)) :=
  Eval.Ok.bind (hs he hη θ) fun _ hv _ hγ => by
    refine ⟨⟨A.sem, B.sem, (performsOf_of_ne hne).2 ⟨Row.mem_close.2 (.inr (.inr (.inl
      ⟨_, hE.within.effects _ (List.mem_cons_self ..), rfl⟩))), A, B, r, hop, rfl, rfl⟩,
      hA.1.close η ▸ hv.fits (hfit.close η), fun a _ ha hx => ?_⟩, hγ⟩
    cases a with
    | value w => exact ⟨(hB.1.close η).symm ▸ ha, hγ.1, hx⟩
    | error e =>
      obtain ⟨-, A', B', r', E, hop', hraise, het⟩ := ha
      obtain ⟨-, -, rfl⟩ : A = A' ∧ B = B' ∧ r = r' := by simpa [hop] using hop'
      refine ⟨hE.raises hη e (E.close η) (Row.mem_close.2 (.inl ⟨E, hraise, rfl⟩)) ?_, hγ.1, hx⟩
      exact ((hr.raise E hraise).1.close η).symm ▸ het

theorem resume_ok {e : Expr} {B R σ : Ty} (hr : fx.row.resume = some (B, R)) (hB : B.Ground)
    (hR : R.Ground) (he : HasType D scope Γ fx e σ) (hfit : Fits σ B) :
    Eval.Ok D Γ η (fx.exits D η) (fun v => Value.Typed D v (R.close η))
      (eval D Copy.memory (n + 1) ((Expr.perform Operation.resume e).substRows θ)) :=
  Eval.Ok.bind (hs he hη θ) fun _ hv _ hγ =>
    ⟨⟨B.sem, R.sem, (performsOf_resume (D := D)).2
        ⟨B, R, Row.mem_close.2 (.inr (.inr (.inr (.inl ⟨_, hr, rfl⟩)))), rfl, rfl⟩,
      hB.1.close η ▸ hv.fits (hfit.close η), fun
        | .value _, _, hw, hx => ⟨(hR.1.close η).symm ▸ hw, hγ.1, hx⟩
        | .error _, _, hw, _ => absurd rfl hw.1⟩, hγ⟩

/-- A handler's clause for an operation of its effect, called on an argument of
the operation's type, ends as `ClauseOk` says, at the exits of its own row `ρc`: a call where the
`with` is may make it, but for the raise and the `io` of the operation's row, and the `resume`
its row holds takes the operation's result type to the `with`'s type (handlers.with and
handlers.resuming). -/
theorem clause_call (hD : D.Typed) {E : Name} {eff : EffectDecl} {R : Name} {r : RecordDecl}
    {hv : Value} {control : Option Ty} {τw : Ty} (hEne : E ≠ Operation.resume.effect)
    (heff : D.effect? E = some eff) (hr : D.record? R = some r)
    (hh : Value.Typed D hv (.record R [])) (hfits : HandlerFits scope fx eff r.fields control)
    (hctl : ∀ τ, control = some τ → τ = τw) {op : Operation} {τ ρ : STy} {v : Value}
    {γ : Copy.State} (hE : op.effect = E)
    (hop : performsOf D ((fx.row.withEffect E).close η) op τ ρ)
    (hvt : Value.Typed D v τ) (hγ : State.Typed D γ Γ η) :
    ∃ c A B B' ρc r₀, hv.clause? op.name = some c ∧ D.operation? op = some (A, B, r₀) ∧
      Value.Typed D c ((Ty.fn [(.let, A)] B' ρc).close η) ∧ Value.Typed D v (A.close η) ∧
      ρc.close η = ρc.close (fun _ => []) ∧ CallAllowed scope fx (ρc.beyond r₀) ∧
      Eval.callAs D Copy.memory (eval D Copy.memory n) control.isSome c [.value v] γ =
        Eval.call D Copy.memory (eval D Copy.memory n) c [.value v] γ ∧
      ClauseExits D Γ η (fx.exits D η) ⟨ρc.close η, fun _ => False, performsOf D (ρc.close η)⟩ op
        (τw.close η) ρ control.isSome
        (Eval.call D Copy.memory (eval D Copy.memory n) c [.value v] γ) := by
  have hne : op ≠ .resume := fun h => hEne (by rw [← hE, h])
  obtain ⟨_, A, B, r₀, hAB, rfl, rfl⟩ := (performsOf_of_ne hne).1 hop
  have ho : eff.ops.lookup op.name = some (A, B, r₀) := by
    simpa [Decls.operation?, hE, heff] using hAB
  obtain ⟨c, ρc, hc, hct, hcl, hres, hraise, hcall, hlate⟩ :=
    HandlerFits.clause hD.wf (List.mem_of_find?_eq_some heff) hr hh hfits ho η
  obtain ⟨hA, hrt, hρc⟩ := hcl.fn_close η
  have hok := call_ok hs hD hct (.value (hA ▸ hvt) .nil) γ hγ
  have hraises : ∀ e, ∀ F ∈ ρc.close η, Value.Typed D e F → ∃ E, ρc.raise = some E ∧ F = E.sem :=
    fun e F hF he => Row.raise_of_close (hρc ▸ hF) he.not_label
  refine ⟨c, A, B, control.getD B, ρc, r₀, hc, hAB, hct, hA ▸ hvt, hρc, hcall, ?_,
    fun e F hF he ρ => ?_, ?_⟩
  · unfold Eval.callAs
    cases control with
    | none => rw [hct.takesControl_eq_false hη hres]; rfl
    | some _ => rfl
  · obtain ⟨E, hE, rfl⟩ := hraises e F hF he
    exact ⟨hne, A, B, r₀, E, hAB, hraise E hE, he⟩
  cases control with
  | none =>
    refine ⟨fun _ h => h.elim, fun op' τ ρ h => ?_, hok.mono (fun w hw => hrt ▸ hw)
      (fun e F hF he => ⟨F, hF, he⟩) (fun _ h => h) fun _ _ _ h => h⟩
    by_cases hr' : op' = .resume
    · subst hr'
      obtain ⟨B', R', hm, -⟩ := (performsOf_resume (D := D)).1 h
      rw [hρc] at hm
      exact absurd hm (Row.resume_not_mem_closed hres)
    · exact hcall.performs op' τ ρ (performsOf_beyond hr' h)
  | some τc =>
    obtain rfl := hctl τc rfl
    refine ⟨fun e F hF he => ?_, ⟨fun _ h => h.elim,
      fun op τ ρ hne h => hcall.performs op τ ρ (performsOf_beyond hne h)⟩, fun τ' ρ' h => ?_, hok⟩
    · obtain ⟨E, hE, -⟩ := hraises e F hF he
      exact hlate rfl (hE ▸ rfl)
    · obtain ⟨B', R', hm, rfl, rfl⟩ := (performsOf_resume (D := D)).1 h
      rw [hρc] at hm
      obtain ⟨rfl, rfl⟩ := Row.resume_of_close hres hm
      exact ⟨fun _ hu => hu, fun _ hr => hrt ▸ hr⟩

/-- `clause_call`, with some exits of the clause (handlers.with). -/
theorem clause_ok (hD : D.Typed) {E : Name} {eff : EffectDecl} {R : Name} {r : RecordDecl}
    {hv : Value} {control : Option Ty} {τw : Ty} (hEne : E ≠ Operation.resume.effect)
    (heff : D.effect? E = some eff) (hr : D.record? R = some r)
    (hh : Value.Typed D hv (.record R [])) (hfits : HandlerFits scope fx eff r.fields control)
    (hctl : ∀ τ, control = some τ → τ = τw) {op : Operation} {τ ρ : STy} {v : Value}
    {γ : Copy.State} (hE : op.effect = E)
    (hop : performsOf D ((fx.row.withEffect E).close η) op τ ρ)
    (hvt : Value.Typed D v τ) (hγ : State.Typed D γ Γ η) :
    ∃ c, hv.clause? op.name = some c ∧ ClauseOk D Γ η (fx.exits D η) op (τw.close η) ρ
      control.isSome (Eval.callAs D Copy.memory (eval D Copy.memory n) control.isSome c [.value v] γ) := by
  obtain ⟨c, _, _, _, _, _, hc, _, _, _, _, _, heq, h⟩ :=
    clause_call hs hη hD hEne heff hr hh hfits hctl hE hop hvt hγ
  exact ⟨c, hc, _, heq ▸ h⟩

theorem withH_ok (hD : D.Typed) {E : Name} {eff : EffectDecl} {h b : Expr} {R : Name}
    {r : RecordDecl} {τ : Ty} (hEne : E ≠ Operation.resume.effect) (heff : D.effect? E = some eff)
    (hh : HasType D scope Γ fx h (.record R [])) (hr : D.record? R = some r)
    (hfits : HandlerFits scope fx eff r.fields none)
    (hb : HasType D scope Γ { fx with row := fx.row.withEffect E } b τ) :
    Eval.Ok D Γ η (fx.exits D η) (fun v => Value.Typed D v (τ.close η))
      (eval D Copy.memory (n + 1) ((Expr.withH E false h b).substRows θ)) :=
  Eval.Ok.bind (hs hh hη θ) fun _ hhv γ hγ =>
    ((hs hb hη θ γ hγ).handleWith Effects.raises_withEffect (fun _ h => h)
      (fun _ _ _ hne hp => performsOf_withEffect hne hp)
      fun _ _ _ _ _ hE hp hvt hγ' =>
        clause_ok hs hη hD hEne heff hr hhv hfits (fun _ h => nomatch h) hE hp hvt hγ').letGo _

theorem withControl_ok (hD : D.Typed) {E : Name} {eff : EffectDecl} {h b : Expr} {R : Name}
    {r : RecordDecl} {σ τ : Ty} (hEne : E ≠ Operation.resume.effect)
    (heff : D.effect? E = some eff) (hh : HasType D scope Γ fx h (.record R []))
    (hr : D.record? R = some r) (hfits : HandlerFits scope fx eff r.fields (some τ))
    (hb : HasType D scope Γ { fx with row := fx.row.withEffect E } b σ) (hfit : Fits σ τ) :
    Eval.Ok D Γ η (fx.exits D η) (fun v => Value.Typed D v (τ.close η))
      (eval D Copy.memory (n + 1) ((Expr.withH E true h b).substRows θ)) :=
  Eval.Ok.bind (hs hh hη θ) fun _ hhv γ hγ =>
    (((hs hb hη θ γ hγ).mono (fun _ hv => hv.fits (hfit.close η)) (fun _ F hF he => ⟨F, hF, he⟩)
        (fun _ h => h) fun _ _ _ h => h).handleWith Effects.raises_withEffect (fun _ h => h)
      (fun _ _ _ hne hp => performsOf_withEffect hne hp)
      fun _ _ _ _ _ hE hp hvt hγ' =>
        clause_ok hs hη hD hEne heff hr hhv hfits (fun _ h => (Option.some.inj h).symm) hE hp hvt
          hγ').letGo _

end

end Stilt
