import Stilt.Quiet.Handling

/-!
# A `with` keeps the world's output and input

A `with` whose block's row reads as no `io` has clauses whose rows read as none, since each
fits within the row around the `with` (handlers.handler-literals). So each clause, called on
an argument of its operation's type, keeps the world, and a `with` keeps what its block
kept: the rests it resumes keep the world they resume in.
-/

namespace Stilt

variable {D : Decls} {Γ : Ctx} {η : REnv}

/-- What a clause of a handler ends with, as `ClauseOk` says, keeping the world `c`. -/
def ClauseKeeps (D : Decls) (Γ : Ctx) (η : REnv) (X : Exits) (op : Operation) (R ρ : STy)
    (control : Bool) (o : Outcome Copy.State Value) (c : World.Io) : Prop :=
  ∃ Xc, o.KeepsIo D Xc c ∧ ClauseExits D Γ η X Xc op R ρ control o

theorem ClauseKeeps.ok {X : Exits} {op : Operation} {R ρ : STy} {control : Bool}
    {o : Outcome Copy.State Value} {c : World.Io} (h : ClauseKeeps D Γ η X op R ρ control o c) :
    ClauseOk D Γ η X op R ρ control o :=
  let ⟨Xc, _, h⟩ := h
  ⟨Xc, h⟩

/-- **Handling keeps the world.** The block's outcome, keeping the world, handled by a
handler whose clauses keep it, keeps it, when an operation of the handler's effect gives
values of one type. -/
theorem Outcome.KeepsIo.handleWith {Xb X : Exits} {R : STy} {effect : Name} {control : Bool}
    {hv : Value} {call : Value → Value → Copy.State → Outcome Copy.State Value}
    (hR : Xb.Raises D X) (hJ : ∀ j, Xb.jumps j → X.jumps j)
    (hout : ∀ op τ ρ, op.effect ≠ effect → Xb.performs op τ ρ → X.performs op τ ρ)
    (huniq : ∀ op τ ρ τ' ρ', op.effect = effect → Xb.performs op τ ρ → Xb.performs op τ' ρ' →
      ρ' = ρ)
    (hcall : ∀ op τ ρ v γ, op.effect = effect → D.Silent op → Xb.performs op τ ρ →
      Value.Typed D v τ → State.Typed D γ Γ η → ∃ c, hv.clause? op.name = some c ∧
        ClauseKeeps D Γ η X op R ρ control (call c v γ) γ.2.io)
    (hok : ∀ op τ ρ v γ, op.effect = effect → Xb.performs op τ ρ → Value.Typed D v τ →
      State.Typed D γ Γ η → ∃ c, hv.clause? op.name = some c ∧
        ClauseOk D Γ η X op R ρ control (call c v γ)) :
    ∀ {o : Outcome Copy.State Value} {c}, o.Ok D Γ η Xb (fun v => Value.Typed D v R) →
      o.KeepsIo D Xb c → (o.handleWith Copy.memory effect control hv call).KeepsIo D X c
  | .done _ _, _, _, h | .raised _ _, _, _, h | .jumped _ _, _, _, h | .ended _ _, _, _, h => h
  | .performed op v γ k, c, ⟨⟨τ, ρ, hop, hvt, hrest⟩, hγ⟩, ⟨hc, hq, hk⟩ => by
    unfold Outcome.handleWith
    split
    · rename_i heff
      obtain ⟨cl, hcl, Xc, hbk, hRc, hck⟩ := hcall op τ ρ v γ heff hq hop hvt hγ
      rw [hcl]
      dsimp only
      subst hc
      have hw : ∀ w : Answer, w.Typed D op ρ → ∀ τ' ρ', Xb.performs op τ' ρ' →
          Value.Typed D v τ' → w.Typed D op ρ' := fun w hw τ' ρ' h _ => by
        rw [huniq op τ ρ τ' ρ' heff hop h]
        exact hw
      cases control with
      | true =>
        obtain ⟨-, hX, hres, hb⟩ := hck
        exact Outcome.KeepsIo.runBody hRc hX hres
          (fun u x hu hx => Outcome.Ok.handleWith hR hJ hout hok (hrest u x hu hx))
          (fun u x hu hx => Outcome.KeepsIo.handleWith hR hJ hout huniq hcall hok
            (hrest u x hu hx) (hk u x hx (hw u hu)))
          hb hbk
      | false =>
        obtain ⟨-, hO, hb⟩ := hck
        exact Outcome.KeepsIo.answer hRc hO (fun w γ' hwt hγ' =>
          Outcome.KeepsIo.handleWith hR hJ hout huniq hcall hok
            (hrest w _ hwt hγ'.2) (hk w _ hγ'.2 (hw w hwt))) hb hbk
    · rename_i heff
      exact ⟨hc, hq, fun w x hx hw => Outcome.KeepsIo.handleWith hR hJ hout huniq hcall hok
        (hrest w x (hw τ ρ (hout op _ _ heff hop) hvt) hx)
        (hk w x hx fun τ' ρ' h hv' => hw τ' ρ' (hout op _ _ heff h) hv')⟩
  | .outOfFuel, _, _, h | .stuck, _, _, h => h

/-- An operation of an effect other than `resume`'s gives values of one type. -/
theorem performsOf_unique {L : List STy} {op : Operation} (hne : op ≠ .resume) {τ ρ τ' ρ' : STy}
    (h : performsOf D L op τ ρ) (h' : performsOf D L op τ' ρ') : ρ' = ρ := by
  obtain ⟨_, A, B, _, hAB, -, rfl⟩ := (performsOf_of_ne hne).1 h
  obtain ⟨_, A', B', _, hAB', -, rfl⟩ := (performsOf_of_ne hne).1 h'
  rw [hAB] at hAB'
  cases hAB'
  rfl

/-- A row that holds `io` holds it beyond a row without `io` too. -/
theorem Row.io_mem_beyond {ρ r : Row} (hr : r.io = false) (h : STy.io ∈ ρ.close η)
    (hc : ρ.close η = ρ.close fun _ => []) : STy.io ∈ (ρ.beyond r).close η := by
  rw [hc] at h
  rcases Row.mem_close.1 h with ⟨E, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
  · exact absurd (show (E.close fun _ => []).IsLabel from h ▸ trivial) (Ty.close_not_label _ E)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact Row.mem_close.2 (.inr (.inr (.inr (.inr ⟨by simp [Row.beyond, h, hr], rfl⟩))))

end Stilt
