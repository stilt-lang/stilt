import Stilt.Handling

/-!
# Where a raise after a `resume` ends a run

A raise that leaves the body of a handler's operation after the body resumed can't answer the
performance a second time, and it leaves the `with` by no other way: it ends the run, as
`Ending.raisedAfterResume` (handlers.raise-after-resume). Only a `with` whose handler takes
control, and whose operation's body resumes on its path, makes that end:

* a handler that resumes answers its performance with the error, whenever its body raises
  (`Outcome.NotLate.answer`);
* a body that takes control and performs no `resume` on its path answers with the error too
  (`Outcome.NotLate.runBody`).

`Program.WellTyped.raisedAfterResume` adds that a well-typed program that ends so declares an
operation that raises and a handler that takes control of it.
-/

namespace Stilt

variable {σ α : Type}

/-- No path through an outcome ends by a raise after a `resume`, whatever answers its
performances. -/
def Outcome.NotLate : Outcome σ α → Prop
  | .ended .raisedAfterResume _ => False
  | .performed _ _ _ k => ∀ w x, (k w x).NotLate
  | _ => True

/-- No path through an outcome performs `resume`. -/
def Outcome.NoResume : Outcome σ α → Prop
  | .performed op _ _ k => op ≠ .resume ∧ ∀ w x, (k w x).NoResume
  | _ => True

namespace Outcome.NotLate

/-- The body of a handler that resumes, and what follows each of its answers. -/
theorem answer {f : Answer → σ → Outcome σ α} (hf : ∀ a s, (f a s).NotLate) :
    ∀ {o : Outcome σ Value}, o.NotLate → (o.answer f).NotLate
  | .done v s, _ => hf (.value v) s
  | .raised e s, _ => hf (.error e) s
  | .jumped _ _, _ | .ended (.panic _) _, _ | .outOfFuel, _ | .stuck, _ => trivial
  | .ended .raisedAfterResume _, h => h
  | .performed _ _ _ _, h => fun w x => answer hf (h w x)

/-- The body of an operation that takes control and never resumes. -/
theorem runBody (M : Memory σ) {resume : Answer → World → Outcome σ Value}
    (hr : ∀ a x, (resume a x).NotLate) :
    ∀ {o : Outcome σ Value}, o.NoResume → o.NotLate → (o.runBody M resume false).NotLate
  | .raised e s, _, _ => hr (.error e) (M.world s)
  | .done _ _, _, _ | .jumped _ _, _, _ | .ended (.panic _) _, _, _ | .outOfFuel, _, _
  | .stuck, _, _ => trivial
  | .ended .raisedAfterResume _, _, h => h
  | .performed op _ _ _, ⟨hne, hk⟩, h => by
    unfold Outcome.runBody
    rw [ite_eq_right hne]
    exact fun w x => runBody M hr (hk w x) (h w x)

/-- **A `with` makes that end only when a body that takes control resumes**: it makes none when
its handler resumes, or when no body of its operations performs `resume` (handlers.raise-after-resume). -/
theorem handleWith (M : Memory σ) {effect : Name} {control : Bool} {hv : Value}
    {call : Value → Value → σ → Outcome σ Value} (hcall : ∀ c v s, (call c v s).NotLate)
    (hres : control = true → ∀ c v s, (call c v s).NoResume) :
    ∀ {o : Outcome σ Value}, o.NotLate → (o.handleWith M effect control hv call).NotLate
  | .done _ _, _ | .raised _ _, _ | .jumped _ _, _ | .ended (.panic _) _, _ | .outOfFuel, _
  | .stuck, _ => trivial
  | .ended .raisedAfterResume _, h => h
  | .performed op v s k, h => by
    unfold Outcome.handleWith
    split
    · cases hv.clause? op.name with
      | none => trivial
      | some c =>
        cases control with
        | true => exact runBody M (fun u x => handleWith M hcall hres (h u x)) (hres rfl c v s) (hcall c v s)
        | false => exact answer (fun w _ => handleWith M hcall hres (h w _)) (hcall c v s)
    · exact fun w x => handleWith M hcall hres (h w x)

end Outcome.NotLate

end Stilt
