import Stilt.Handling
import Stilt.Soundness.Outcome

/-!
# Handling keeps outcomes sound

A `with` whose clauses end soundly, called on arguments of their operations'
types, ends soundly: a handler that resumes ends each clause with a value of
the type its operation gives, or with an error that its operation raises, which answers the
performance, and one that takes control ends each with a value of the `with`'s type, its
`resume`s taking values of the type the operation gives to rests of the block of the `with`'s
type (handlers.resuming). A body's raise never leaves the `with`: before the `resume` it
answers the performance, and after it, it ends the program (handlers.raise-after-resume). Every
other performance of the block goes on with the `with`'s exits.
-/

namespace Stilt

variable {D : Decls} {Γ : Ctx} {η : REnv}

/-- An outcome whose frames are all `γ`'s, which are of `Γ`, each in the world the outcome
had, is as sound as it was. -/
theorem Outcome.Ok.lift {X : Exits} {P : Value → Prop} {γ : Copy.State}
    (hγ : Frame.Typed D γ.1 Γ η) :
    ∀ {o : Outcome Copy.State Value}, o.Ok D Γ η X P → (o.lift Copy.memory γ).Ok D Γ η X P
  | .done _ _, ⟨ha, _, hw⟩ => ⟨ha, hγ, hw⟩
  | .raised _ _, ⟨he, _, hw⟩ => ⟨he, hγ, hw⟩
  | .jumped _ _, ⟨hj, _, hw⟩ => ⟨hj, hγ, hw⟩
  | .ended (.panic _) _, ⟨_, hw⟩ => ⟨hγ, hw⟩
  | .ended .raisedAfterResume _, ⟨hD, _, hw⟩ => ⟨hD, hγ, hw⟩
  | .performed _ _ _ _, ⟨⟨τ, ρ, hop, hv, hk⟩, _, hw⟩ =>
    ⟨⟨τ, ρ, hop, hv, fun w x hw hx => Outcome.Ok.lift hγ (hk w x hw hx)⟩, hγ, hw⟩
  | .outOfFuel, h => h
  | .stuck, h => h

/-- What the `resume` of the body of a handler's operation takes, at the
exits `Xr` of the body: a value of the type `ρ` the operation gives, whose rest
of the block ends with a value of the `with`'s type `R`. -/
def Exits.Resumes (D : Decls) (Xr : Exits) (ρ R : STy) : Prop :=
  ∀ τ' ρ', Xr.performs .resume τ' ρ' →
    (∀ u, Value.Typed D u τ' → Value.Typed D u ρ) ∧ ∀ r, Value.Typed D r R → Value.Typed D r ρ'

/-- The error types that a handler's body may raise, `Xc.raises`, are those that its operation
raises (handlers.handler-literals). -/
def Exits.RaisesFor (D : Decls) (Xc : Exits) (op : Operation) : Prop :=
  ∀ e, ∀ F ∈ Xc.raises, Value.Typed D e F → ∀ ρ, (Answer.error e).Typed D op ρ

/-- A body that takes control and may raise is that of a handler that may raise in control. -/
def Exits.LateRaises (D : Decls) (Xc : Exits) : Prop :=
  ∀ e, ∀ F ∈ Xc.raises, Value.Typed D e F → D.RaisesInControl

/-- Every operation of `Xc` but `resume`, and every jump, is one of `X`: a handler's body leaves
the `with` by no other way. -/
structure Exits.Leaves (Xc X : Exits) : Prop where
  jumps : ∀ j, Xc.jumps j → X.jumps j
  performs : ∀ op τ ρ, op ≠ .resume → Xc.performs op τ ρ → X.performs op τ ρ

/-- The body of a handler that takes control of `op`, whose `resume`s take values of `ρ` to rests
of the block that end soundly, ends soundly. -/
theorem Outcome.Ok.runBody {X Xr : Exits} {R ρ : STy} {op₀ : Operation}
    {resume : Answer → World → Outcome Copy.State Value}
    (hR : Xr.RaisesFor D op₀) (hD : Xr.LateRaises D) (hX : Xr.Leaves X)
    (hres : Xr.Resumes D ρ R)
    (hr : ∀ a x, a.Typed D op₀ ρ → World.Typed D x →
      (resume a x).Ok D Γ η X (fun v => Value.Typed D v R)) {resumed : Bool} :
    ∀ {o : Outcome Copy.State Value}, o.Ok D Γ η Xr (fun v => Value.Typed D v R) →
      (o.runBody Copy.memory resume resumed).Ok D Γ η X (fun v => Value.Typed D v R)
  | .done _ _, h => h
  | .raised e γ, ⟨⟨F, hF, he⟩, h⟩ => by
    unfold Outcome.runBody
    cases resumed
    · exact hr (.error e) _ (hR e F hF he ρ) h.2
    · exact ⟨hD e F hF he, h⟩
  | .jumped j _, ⟨hj, h⟩ => ⟨hX.jumps j hj, h⟩
  | .ended (.panic _) _, h => h
  | .ended .raisedAfterResume _, h => h
  | .performed op u γ k, ⟨⟨τ, ρ', hop, hu, hk⟩, hγ⟩ => by
    unfold Outcome.runBody
    split
    · rename_i h
      subst h
      obtain ⟨hu', hr'⟩ := hres τ ρ' hop
      exact (hr (.value u) _ (hu' u hu) hγ.2).bind fun r γ₃ hrt hγ₃ =>
        Outcome.Ok.lift hγ₃.1 (Outcome.Ok.runBody hR hD hX hres hr (hk (.value r) _ (hr' r hrt) hγ₃.2))
    · rename_i h
      exact ⟨⟨τ, ρ', hX.performs op _ _ h hop, hu, fun w x hw hx =>
        Outcome.Ok.runBody hR hD hX hres hr (hk w x hw hx)⟩, hγ⟩
  | .outOfFuel, h => h
  | .stuck, h => h

/-- The body of a handler that resumes `op`, whose value or error answers the performance, and
whose rest of the block ends soundly with each answer, ends soundly. -/
theorem Outcome.Ok.answer {X Xc : Exits} {R ρ : STy} {op₀ : Operation}
    {f : Answer → Copy.State → Outcome Copy.State Value} (hR : Xc.RaisesFor D op₀)
    (hJ : ∀ j, Xc.jumps j → X.jumps j) (hO : Xc.Performs X)
    (hf : ∀ a γ, a.Typed D op₀ ρ → State.Typed D γ Γ η →
      (f a γ).Ok D Γ η X (fun v => Value.Typed D v R)) :
    ∀ {o : Outcome Copy.State Value}, o.Ok D Γ η Xc (fun v => Value.Typed D v ρ) →
      (o.answer f).Ok D Γ η X (fun v => Value.Typed D v R)
  | .done v γ, ⟨hv, h⟩ => hf (.value v) γ hv h
  | .raised e γ, ⟨⟨F, hF, he⟩, h⟩ => hf (.error e) γ (hR e F hF he ρ) h
  | .jumped j _, ⟨hj, h⟩ => ⟨hJ j hj, h⟩
  | .ended (.panic _) _, h => h
  | .ended .raisedAfterResume _, h => h
  | .performed op _ _ _, ⟨⟨τ, ρ', hop, hv, hk⟩, hγ⟩ =>
    ⟨⟨τ, ρ', hO op _ _ hop, hv, fun w x hw hx => Outcome.Ok.answer hR hJ hO hf (hk w x hw hx)⟩, hγ⟩
  | .outOfFuel, h => h
  | .stuck, h => h

/-- What a clause of a handler for `op`, leaving its body by the exits `Xc`, ends with, called on
an argument of its operation's type from a frame of `Γ`: for a handler that takes control, a value
of the `with`'s type `R`, at exits whose `resume` takes the operation's type
`ρ`; for one that resumes, a value of `ρ`. It raises only what `op` does, and leaves the `with`
by the exits `X` (handlers.with). -/
def ClauseExits (D : Decls) (Γ : Ctx) (η : REnv) (X Xc : Exits) (op : Operation) (R ρ : STy)
    (control : Bool) (o : Outcome Copy.State Value) : Prop :=
  Exits.RaisesFor D Xc op ∧
    if control then
      Xc.LateRaises D ∧ Xc.Leaves X ∧ Xc.Resumes D ρ R ∧
        o.Ok D Γ η Xc (fun w => Value.Typed D w R)
    else (∀ j, Xc.jumps j → X.jumps j) ∧ Xc.Performs X ∧ o.Ok D Γ η Xc (fun w => Value.Typed D w ρ)

/-- What a clause of a handler for `op` ends with, by some exits. -/
def ClauseOk (D : Decls) (Γ : Ctx) (η : REnv) (X : Exits) (op : Operation) (R ρ : STy)
    (control : Bool) (o : Outcome Copy.State Value) : Prop :=
  ∃ Xc, ClauseExits D Γ η X Xc op R ρ control o

/-- **Handling keeps outcomes sound.** The block's outcome, sound with the
exits `Xb`, handled by a handler whose clauses end soundly, is sound with the
`with`'s exits `X`. -/
theorem Outcome.Ok.handleWith {Xb X : Exits} {R : STy} {effect : Name} {control : Bool}
    {hv : Value} {call : Value → Value → Copy.State → Outcome Copy.State Value}
    (hR : Xb.Raises D X) (hJ : ∀ j, Xb.jumps j → X.jumps j)
    (hout : ∀ op τ ρ, op.effect ≠ effect → Xb.performs op τ ρ → X.performs op τ ρ)
    (hcall : ∀ op τ ρ v γ, op.effect = effect → Xb.performs op τ ρ → Value.Typed D v τ →
      State.Typed D γ Γ η → ∃ c, hv.clause? op.name = some c ∧
        ClauseOk D Γ η X op R ρ control (call c v γ)) :
    ∀ {o : Outcome Copy.State Value}, o.Ok D Γ η Xb (fun v => Value.Typed D v R) →
      (o.handleWith Copy.memory effect control hv call).Ok D Γ η X (fun v => Value.Typed D v R)
  | .done _ _, h => h
  | .raised e _, ⟨⟨F, hF, he⟩, h⟩ => ⟨hR e F hF he, h⟩
  | .jumped j _, ⟨hj, h⟩ => ⟨hJ j hj, h⟩
  | .ended (.panic _) _, h => h
  | .ended .raisedAfterResume _, h => h
  | .performed op v γ k, ⟨⟨τ, ρ, hop, hvt, hk⟩, hγ⟩ => by
    unfold Outcome.handleWith
    split
    · rename_i heff
      obtain ⟨c, hc, Xc, hRc, hcall'⟩ := hcall op τ ρ v γ heff hop hvt hγ
      rw [hc]
      dsimp only
      cases control with
      | true =>
        obtain ⟨hD, hX, hres, hb⟩ := hcall'
        exact hb.runBody hRc hD hX hres fun u x hu hx =>
          Outcome.Ok.handleWith hR hJ hout hcall (hk u x hu hx)
      | false =>
        obtain ⟨hJc, hOc, hb⟩ := hcall'
        exact hb.answer hRc hJc hOc fun w _ hw hγ' =>
          Outcome.Ok.handleWith hR hJ hout hcall (hk w _ hw hγ'.2)
    · rename_i heff
      exact ⟨⟨τ, ρ, hout op _ _ heff hop, hvt, fun w x hw hx =>
        Outcome.Ok.handleWith hR hJ hout hcall (hk w x hw hx)⟩, hγ⟩
  | .outOfFuel, h => h
  | .stuck, h => h

end Stilt
