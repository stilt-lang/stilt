import Stilt.OneShot.Outcomes

/-!
# Handlers that resume at most once

The body of an operation of a handler that takes control runs the rest of the
`with`'s block once for each `resume` it performs (handlers.resuming), so a
body that performs at most one on each path runs it at most once: a body that raises before it
resumes runs it once too, from the error, and is over (handlers.with). The
`with` performs no more `resume`s of the code around it than its block does: a
`with` names an effect other than that of `resume`, so the block's pass
through it. A call ends with the count of its callee's body.
-/

namespace Stilt

/-- The clause of a one-shot handler is one-shot. -/
theorem Value.OneShot.clause {handler c : Value} {op : Name} (hh : handler.OneShot)
    (hc : handler.clause? op = some c) : c.OneShot := by
  cases handler <;> simp only [Value.clause?, reduceCtorEq] at hc
  cases hh with
  | record hfs => exact hfs _ (mem_of_lookup hc)

namespace Outcome.OneShot

variable {α : Type} {P : α → Prop}

theorem fault {f : Fault} {s : Copy.State} (hs : State.OneShot s) {n : Nat} :
    (Outcome.fault f s : Outcome Copy.State α).OneShot P n := by
  cases f <;> first | exact hs | trivial

/-- The body of a clause that takes control, with at most one performance
of `resume` on each path, and none once it has resumed, each running a rest with at most `m`:
the `with` performs at most `m` on each path, and none once the body has resumed. A raise before
the `resume` runs the rest once, and nothing of the body after it. -/
theorem runBody (w : WriteBack) {resume : Answer → World → Outcome Copy.State Value} {m : Nat}
    (hr : ∀ u x, u.Holds Value.OneShot → x.All Value.OneShot →
      (resume u x).OneShot Value.OneShot m) :
    ∀ {c : Nat} {resumed : Bool} {o : Outcome Copy.State Value}, c ≤ (if resumed then 0 else 1) →
      o.OneShot Value.OneShot c → (o.runBody (Copy.memoryWith w) resume resumed).OneShot
        Value.OneShot (if resumed then 0 else m)
  | _, true, .raised _ _, _, h => h.2
  | _, false, .raised e _, _, h => hr (.error e) _ h.1 h.2.2
  | c, resumed, .performed op u s k, hc, h => by
    unfold Outcome.runBody
    by_cases hop : op = Operation.resume
    · rw [ite_eq_left hop]
      have h' := h.2.2
      simp only [hop, ↓reduceIte] at h'
      cases resumed
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
        obtain rfl : c = 1 := by omega
        exact bind (b := 0) (f := fun r s' =>
          ((k (.value r) s'.2).runBody (Copy.memoryWith w) resume true).lift (Copy.memoryWith w) s')
          (fun r s' (hr' : r.OneShot) hs' => lift w hs' (by
            simpa using runBody w hr (resumed := true) (Nat.le_refl 0) (h'.2 (.value r) s'.2 hr' hs'.2)))
          (hr (.value u) s.2 h.1 h.2.1.2)
      · simp only [↓reduceIte] at hc
        omega
    · rw [ite_eq_right hop]
      exact performed h.1 h.2.1 (fun hop' => absurd hop' hop) fun u x hw hx => by
        simpa [hop] using runBody w hr hc (by simpa [hop] using h.rest hw hx)
  | _, resumed, .done _ _, _, h => ⟨h.1, h.2⟩
  | _, resumed, .jumped _ _, _, h => ⟨h.1, h.2⟩
  | _, _, .ended _ _, _, h | _, _, .outOfFuel, _, h | _, _, .stuck, _, h => h

/-- The rest after the body of a clause that resumes, with at most `b` performances of `resume` on
each path after each answer. -/
theorem answer {β : Type} {Q : β → Prop} {f : Answer → Copy.State → Outcome Copy.State β} {b : Nat}
    (hf : ∀ a s, a.Holds Value.OneShot → State.OneShot s → (f a s).OneShot Q b) :
    ∀ {o : Outcome Copy.State Value}, o.OneShot Value.OneShot 0 → (o.answer f).OneShot Q b
  | .done x s, h => hf (.value x) s h.1 h.2
  | .raised e s, h => hf (.error e) s h.1 h.2
  | .performed op _ _ _, h => by
    have h' := h.2.2
    by_cases hop : op = Operation.resume
    · simp only [hop, ↓reduceIte] at h'
      omega
    · refine performed h.1 h.2.1 (fun hop' => absurd hop' hop) fun w x hw hx => ?_
      simpa [hop] using answer hf (by simpa [hop] using h.rest hw hx)
  | .jumped _ _, h => ⟨h.1, h.2⟩
  | .ended _ _, h | .outOfFuel, h | .stuck, h => h

/-- A `with` of a one-shot handler whose clauses' calls perform at most one
`resume` when it takes control, and none otherwise, keeps its block's count:
the block's own `resume`s go through it, since its effect is another. -/
theorem handleWith (w : WriteBack) {effect : Name} (heff : effect ≠ Operation.resume.effect)
    {control : Bool} {handler : Value}
    {call : Value → Value → Copy.State → Outcome Copy.State Value} (hh : handler.OneShot)
    (hcall : ∀ c v s, c.OneShot → v.OneShot → State.OneShot s →
      (call c v s).OneShot Value.OneShot (if control then 1 else 0)) :
    ∀ {n : Nat} {o : Outcome Copy.State Value}, o.OneShot Value.OneShot n →
      (o.handleWith (Copy.memoryWith w) effect control handler call).OneShot Value.OneShot n
  | n, .performed op v s k, h => by
    unfold Outcome.handleWith
    split <;> rename_i heq
    · have hop : op ≠ Operation.resume := fun hop => heff (hop ▸ heq).symm
      have hk : ∀ u x, u.Holds Value.OneShot → x.All Value.OneShot → (k u x).OneShot Value.OneShot n :=
        fun u x hw hx => by simpa [hop] using h.rest hw hx
      split
      · trivial
      · rename_i c hc
        have hcv := hcall c v s (hh.clause hc) h.1 h.2.1
        split <;> rename_i hctl
        · simp only [hctl, ↓reduceIte] at hcv
          simpa using runBody w (resumed := false)
            (fun u x hu hx => handleWith w heff hh hcall (hk u x hu hx)) (Nat.le_refl 1) hcv
        · simp only [hctl] at hcv
          exact answer (fun u s' hw hs' => handleWith w heff hh hcall (hk u _ hw hs'.2)) (by simpa using hcv)
    · exact performed h.1 h.2.1 (fun hop => by
        have h' := h.2.2; simp only [hop, ↓reduceIte] at h'; exact h'.1)
        fun _ _ hw hx => handleWith w heff hh hcall (h.rest hw hx)
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h | _, .ended _ _, h
  | _, .outOfFuel, h | _, .stuck, h => h

/-- A callee's outcome, the call left from a one-shot frame, a performance's
rest included. -/
theorem leaveCall (w : WriteBack) {s : Copy.State} (hs : State.OneShot s)
    {bound : List (Name × Passed)} :
    ∀ {n : Nat} {o : Outcome Copy.State Value}, o.OneShot Value.OneShot n →
      (o.leaveCall (Copy.memoryWith w) bound s).OneShot Value.OneShot n
  | _, .done _ s', h | _, .raised _ s', h | _, .ended _ s', h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      first
        | exact ⟨h.1, Frame.OneShot.leave h.2.1 _ hs.1 hfr, h.2.2⟩
        | exact ⟨Frame.OneShot.leave h.1 _ hs.1 hfr, h.2⟩
    | error f => first | exact fault (s := (Copy.memoryWith w).setWorld s ((Copy.memoryWith w).world s')) ⟨hs.1, h.2.2⟩ | exact fault (s := (Copy.memoryWith w).setWorld s ((Copy.memoryWith w).world s')) ⟨hs.1, h.2⟩
  | _, .jumped (.ret _) s', h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      exact ⟨h.1, Frame.OneShot.leave h.2.1 _ hs.1 hfr, h.2.2⟩
    | error f => exact fault (s := (Copy.memoryWith w).setWorld s ((Copy.memoryWith w).world s')) ⟨hs.1, h.2.2⟩
  | _, .jumped .brk _, _ | _, .jumped .cont _, _ => trivial
  | _, .performed _ _ s' _, h => by
    simp only [Outcome.leaveCall]
    cases hle : (Copy.memoryWith w).leave s s' bound with
    | ok s'' =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_leave_ok _ hle
      exact performed h.1 ⟨Frame.OneShot.leave h.2.1.1 _ hs.1 hfr, h.2.1.2⟩ (fun hop => by
        have h' := h.2.2; simp only [hop, ↓reduceIte] at h'; exact h'.1)
        fun _ _ hu hx => leaveCall w hs (h.rest hu hx)
    | error f => exact fault (s := (Copy.memoryWith w).setWorld s ((Copy.memoryWith w).world s')) ⟨hs.1, h.2.1.2⟩
  | _, .outOfFuel, _ | _, .stuck, _ => trivial

end Outcome.OneShot

end Stilt
