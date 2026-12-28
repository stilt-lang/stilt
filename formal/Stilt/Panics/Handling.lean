import Stilt.Panics.Calls

/-!
# Handlers without panics

A `with` whose handler is a panic-free value, a record of closures with
panic-free bodies, handles a panic-free block's performances without a panic of
its own: each clause it calls is panic-free, on a panic-free argument, from the
frame the performance left, and resuming the rest of the block or ending the
`with` with the clause's value adds nothing (handlers.with, handlers.resuming
and handlers.implicit-effects-and-capabilities).
-/

namespace Stilt

variable {lim : Limited}

/-- The clause of a panic-free handler is panic-free. -/
theorem Value.PanicFree.clause {handler c : Value} {op : Name} (hh : handler.PanicFree lim)
    (hc : handler.clause? op = some c) : c.PanicFree lim := by
  cases handler <;> simp only [Value.clause?, reduceCtorEq] at hc
  cases hh with
  | record hfs => exact hfs _ (mem_of_lookup hc)

namespace Outcome.PanicFree

variable {α : Type} {P : α → Prop} (w : WriteBack)

/-- A clause's outcome as the `with`'s, on a panic-free frame, in the world the clause
left. -/
theorem lift {s : Copy.State} (hs : Frame.PanicFree lim s.1) :
    ∀ {o : Outcome Copy.State α}, o.PanicFree lim P → (o.lift (Copy.memoryWith w) s).PanicFree lim P
  | .done _ _, h => ⟨h.1, hs, h.2.2⟩
  | .raised _ _, h => ⟨h.1, hs, h.2.2⟩
  | .jumped _ _, h => ⟨h.1, hs, h.2.2⟩
  | .ended _ _, h => ⟨h.1, hs, h.2.2⟩
  | .performed _ _ _ _, ⟨hv, hs', hk⟩ => ⟨hv, ⟨hs, hs'.2⟩, fun u x hu hx => lift hs (hk u x hu hx)⟩
  | .outOfFuel, h | .stuck, h => h

/-- The rest after the body of a clause that resumes, panic-free from each panic-free answer. -/
theorem answer {β : Type} {Q : β → Prop} {f : Answer → Copy.State → Outcome Copy.State β}
    (hf : ∀ a s, a.Holds (Value.PanicFree lim) → State.PanicFree lim s → (f a s).PanicFree lim Q) :
    ∀ {o : Outcome Copy.State Value}, o.PanicFree lim (Value.PanicFree lim) →
      (o.answer f).PanicFree lim Q
  | .done a s, h => hf (.value a) s h.1 h.2
  | .raised e s, h => hf (.error e) s h.1 h.2
  | .performed _ _ _ _, ⟨hv, hs, hk⟩ => ⟨hv, hs, fun w x hw hx => answer hf (hk w x hw hx)⟩
  | .jumped _ _, h | .ended _ _, h | .outOfFuel, h | .stuck, h => h

/-- The body of a clause that takes control, each `resume` running a panic-free rest. -/
theorem runBody {resume : Answer → World → Outcome Copy.State Value}
    (hr : ∀ u x, u.Holds (Value.PanicFree lim) → x.All (Value.PanicFree lim) →
      (resume u x).PanicFree lim (Value.PanicFree lim)) :
    ∀ {resumed : Bool} {o : Outcome Copy.State Value}, o.PanicFree lim (Value.PanicFree lim) →
      (o.runBody (Copy.memoryWith w) resume resumed).PanicFree lim (Value.PanicFree lim)
  | true, .raised _ _, h => ⟨trivial, h.2⟩
  | false, .raised e _, h => hr (.error e) _ h.1 h.2.2
  | _, .performed op u s k, ⟨hu, hs, hk⟩ => by
    unfold Outcome.runBody
    split
    · exact bind (hr (.value u) _ hu hs.2) fun r s' _ hr' hs' =>
        lift w hs'.1 (runBody hr (hk (.value r) _ hr' hs'.2))
    · exact ⟨hu, hs, fun u' x hu' hx => runBody hr (hk u' x hu' hx)⟩
  | _, .done _ _, h | _, .jumped _ _, h | _, .ended _ _, h | _, .outOfFuel, h | _, .stuck, h => h

/-- A `with` of a panic-free handler, whose clauses' calls on panic-free arguments
are panic-free, keeps a panic-free block's outcome panic-free. -/
theorem handleWith {effect : Name} {control : Bool} {handler : Value}
    {call : Value → Value → Copy.State → Outcome Copy.State Value} (hh : handler.PanicFree lim)
    (hcall : ∀ c v s, c.PanicFree lim → v.PanicFree lim → State.PanicFree lim s →
      (call c v s).PanicFree lim (Value.PanicFree lim)) :
    ∀ {o : Outcome Copy.State Value}, o.PanicFree lim (Value.PanicFree lim) →
      (o.handleWith (Copy.memoryWith w) effect control handler call).PanicFree lim (Value.PanicFree lim)
  | .performed op v s k, ⟨hv, hs, hk⟩ => by
    unfold Outcome.handleWith
    split
    · split
      · trivial
      · rename_i c hc
        have hcv := hcall c v s (hh.clause hc) hv hs
        split
        · exact runBody w (fun u x hu hx => handleWith hh hcall (hk u x hu hx)) hcv
        · exact answer (fun u _ hu hs' => handleWith hh hcall (hk u _ hu hs'.2)) hcv
    · exact ⟨hv, hs, fun u x hu hx => handleWith hh hcall (hk u x hu hx)⟩
  | .done _ _, h | .raised _ _, h | .jumped _ _, h | .ended _ _, h | .outOfFuel, h | .stuck, h => h

end Outcome.PanicFree

end Stilt
