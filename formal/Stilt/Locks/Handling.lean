import Stilt.Locks.Outcomes
import Stilt.Handling

/-!
# Calls and handlers without a site

A call left from a clear frame writes clear values back, and keeps to the world that the callee's
outcome keeps to. A `with` whose clauses' calls keep to their worlds adds nothing of its own:
the body of a clause that takes control runs the rest of the block at each `resume`, and the
rest goes on from the world the clause left (facts.inference).
-/

namespace Stilt

variable {S : Site} {K : S.Kept} {D : Decls} {L : List Name}

namespace Outcome.Clear

variable {α : Type} {P : α → Prop}

/-- A callee's outcome, the call left from a clear frame, a performance's rest included. -/
theorem leaveCall (w : WriteBack) {s : Copy.State} (hs : Frame.Clear S D L s.1)
    {bound : List (Name × Passed)} :
    ∀ {x : World} {o : Outcome Copy.State Value}, o.Clear K D L (Value.Clear S D L) x →
      (o.leaveCall (Copy.memoryWith w) bound s).Clear K D L (Value.Clear S D L) x
  | _, .done _ s', h | _, .raised _ s', h | _, .jumped (.ret _) s', h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      exact ⟨h.1, ⟨Frame.Clear.leave h.2.1.1 _ hs hfr, h.2.1.2⟩, h.2.2⟩
    | error f => exact fault (s := (s.1, s'.2)) ⟨hs, h.2.1.2⟩ h.2.2
  | _, .panicked _ s', h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      exact ⟨⟨Frame.Clear.leave h.1.1 _ hs hfr, h.1.2⟩, h.2⟩
    | error f => exact fault (s := (s.1, s'.2)) ⟨hs, h.1.2⟩ h.2
  | _, .jumped .brk _, _ | _, .jumped .cont _, _ => trivial
  | _, .performed _ _ s' _, h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      exact ⟨h.1, ⟨Frame.Clear.leave h.2.1.1 _ hs hfr, h.2.1.2⟩, h.2.2.1,
        fun u y hu hy => leaveCall w hs (h.2.2.2 u y hu hy)⟩
    | error f => exact fault (s := (s.1, s'.2)) ⟨hs, h.2.1.2⟩ h.2.2.1
  | _, .outOfFuel, _ | _, .stuck, _ => trivial

/-- The body of a clause that takes control, each `resume` running a rest that keeps to the world
it is resumed in. -/
theorem runBody (w : WriteBack) {resume : Value → World → Outcome Copy.State Value}
    (hr : ∀ u y, u.Clear S D L → World.Clear S D L y →
      (resume u y).Clear K D L (Value.Clear S D L) y) :
    ∀ {x : World} {o : Outcome Copy.State Value}, o.Clear K D L (Value.Clear S D L) x →
      (o.runBody (Copy.memoryWith w) resume).Clear K D L (Value.Clear S D L) x
  | x, .performed op u s k, h => by
    unfold Outcome.runBody
    split
    · exact weaken h.2.2.1 (bind (fun r s' hr' hs' =>
        lift w hs'.1 (runBody w hr (h.2.2.2 r s'.2 hr' hs'.2))) (hr u s.2 h.1 h.2.1.2))
    · exact ⟨h.1, h.2.1, h.2.2.1, fun u' y hu hy => runBody w hr (h.2.2.2 u' y hu hy)⟩
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h | _, .panicked _ _, h
  | _, .outOfFuel, h | _, .stuck, h => h

/-- A `with` of a clear handler whose clauses' calls keep to their worlds. -/
theorem handleWith (w : WriteBack) {effect : Name} {control : Bool} {handler : Value}
    {call : Value → Value → Copy.State → Outcome Copy.State Value}
    (hh : handler.Clear S D L)
    (hcall : ∀ c v s, c.Clear S D L → v.Clear S D L → State.Clear S D L s →
      (call c v s).Clear K D L (Value.Clear S D L) s.2) :
    ∀ {x : World} {o : Outcome Copy.State Value}, o.Clear K D L (Value.Clear S D L) x →
      (o.handleWith (Copy.memoryWith w) effect control handler call).Clear K D L
        (Value.Clear S D L) x
  | x, .performed op v s k, h => by
    unfold Outcome.handleWith
    split
    · split
      · trivial
      · rename_i c hc
        have hcv := hcall c v s (hh.clause hc) h.1 h.2.1
        split
        · exact weaken h.2.2.1
            (runBody w (fun u y hu hy => handleWith w hh hcall (h.2.2.2 u y hu hy)) hcv)
        · exact weaken h.2.2.1
            (bind (fun u s' hu hs' => handleWith w hh hcall (h.2.2.2 u s'.2 hu hs'.2)) hcv)
    · exact ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => handleWith w hh hcall (h.2.2.2 u y hu hy)⟩
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h | _, .panicked _ _, h
  | _, .outOfFuel, h | _, .stuck, h => h

end Outcome.Clear

end Stilt
