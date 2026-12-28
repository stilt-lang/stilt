import Stilt.Locks.Handling
import Stilt.InPlace.Steps

/-!
# Steps that are no site

Each combinator of `Stilt.Semantics` keeps `Eval.Clear` in copy-in, copy-out, whatever its order
of write-back: a sequence of steps that keep to their worlds keeps to its own, an operation that
is no site of the fact does, and so does a `when` where a `when` is none, and a step that makes or
moves values makes clear ones from clear ones (facts.inference).
-/

namespace Stilt

variable {S : Site} {K : S.Kept} {D : Decls} {L : List Name}

namespace Eval.Clear

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem mono {m : Eval Copy.State α} (h : Eval.Clear K D L P m) {R : α → Prop}
    (hPR : ∀ a, P a → R a) : Eval.Clear K D L R m := fun s hs => (h s hs).mono hPR

theorem pure {a : α} (h : P a) : Eval.Clear K D L P (Pure.pure a) := fun s hs =>
  ⟨h, hs, K.refl s.2⟩

theorem bind {m : Eval Copy.State α} {f : α → Eval Copy.State β}
    (hm : Eval.Clear K D L P m) (hf : ∀ x, P x → Eval.Clear K D L Q (f x)) :
    Eval.Clear K D L Q (m >>= f) := fun s hs =>
  Outcome.Clear.bind (fun x s' hx hs' => hf x hx s' hs') (hm s hs)

theorem stuck : Eval.Clear K D L P (Eval.fail .stuck : Eval Copy.State α) := fun _ _ => trivial

theorem fail {f : Fault} : Eval.Clear K D L P (Eval.fail f : Eval Copy.State α) := fun s hs =>
  Outcome.Clear.fault hs (K.refl s.2)

theorem outOfFuel : Eval.Clear K D L P (Eval.outOfFuel : Eval Copy.State α) := fun _ _ => trivial

theorem ofExcept {x : Except Fault α} (h : ∀ a, x = .ok a → P a) :
    Eval.Clear K D L P (Eval.ofExcept x) := by
  intro s hs
  cases x with
  | ok a => exact ⟨h a rfl, hs, K.refl s.2⟩
  | error f => exact Outcome.Clear.fault hs (K.refl s.2)

/-- An operation that is no site. -/
theorem run (w : WriteBack) {o : Op} (ho : S.op o = false) {vs : List Value} (hvs : ∀ v ∈ vs, v.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.world (Copy.memoryWith w) (o.run vs)) := by
  rintro ⟨fr, x⟩ hs
  cases hf : o.run vs x with
  | ok p =>
    rw [show Eval.world (Copy.memoryWith w) (o.run vs) (fr, x) = .done p.1 (fr, p.2) from
      Eval.world_ok hf]
    exact ⟨Op.run_hereditary Value.Clear.hereditary .unit hvs hf,
      ⟨hs.1, fun hc => (hs.2 hc).run hvs hf⟩, K.run ho hf⟩
  | error e =>
    rw [show Eval.world (Copy.memoryWith w) (o.run vs) (fr, x) = .fault e (fr, x) from
      Eval.world_error hf]
    exact Outcome.Clear.fault hs (K.refl x)

theorem inspect {f : Copy.State → Except Fault α}
    (h : ∀ s a, State.Clear S D L s → f s = .ok a → P a) :
    Eval.Clear K D L P (Eval.inspect f) := fun s hs => ofExcept (h s · hs) s hs

theorem update {f : Copy.State → Except Fault Copy.State}
    (h : ∀ s s', Frame.Clear S D L s.1 → f s = .ok s' → Frame.Clear S D L s'.1 ∧ s'.2 = s.2) :
    Eval.Clear K D L (fun _ => True) (Eval.update f) := by
  intro s hs
  unfold Eval.update
  cases hf : f s with
  | ok s' =>
    obtain ⟨h₁, h₂⟩ := h s s' hs.1 hf
    exact ⟨trivial, ⟨h₁, h₂ ▸ hs.2⟩, h₂ ▸ K.refl s.2⟩
  | error e => exact Outcome.Clear.fault hs (K.refl s.2)

theorem throw {e : Value} (he : e.Clear S D L) :
    Eval.Clear K D L P (Eval.throw e : Eval Copy.State α) := fun s hs => ⟨he, hs, K.refl s.2⟩

theorem jump {j : Jump} (hj : j.Clear S D L) :
    Eval.Clear K D L P (Eval.jump j : Eval Copy.State α) := fun s hs => ⟨hj, hs, K.refl s.2⟩

theorem handle {m : Eval Copy.State α} {h : Value → Eval Copy.State α}
    (hm : Eval.Clear K D L P m) (hh : ∀ e, e.Clear S D L → Eval.Clear K D L P (h e)) :
    Eval.Clear K D L P (Eval.handle m h) := fun s hs =>
  Outcome.Clear.handle (fun e s' he hs' => hh e he s' hs') (hm s hs)

theorem turn {R : Value → Prop} {m : Eval Copy.State Value} (hm : Eval.Clear K D L R m) :
    Eval.Clear K D L (fun _ => True) (Eval.turn m) := fun s hs => (hm s hs).turn

theorem ite (b : Bool) {m₁ m₂ : Eval Copy.State α} (h₁ : Eval.Clear K D L P m₁)
    (h₂ : Eval.Clear K D L P m₂) : Eval.Clear K D L P (if b then m₁ else m₂) := by
  cases b
  · exact h₂
  · exact h₁

theorem asBool {v : Value} :
    Eval.Clear K D L (fun _ => True) (Eval.asBool v : Eval Copy.State Bool) := by
  cases v <;> first | exact pure trivial | exact stuck

theorem asInt {v : Value} :
    Eval.Clear K D L (fun _ => True) (Eval.asInt v : Eval Copy.State Int) := by
  cases v <;> first | exact pure trivial | exact stuck

theorem asList {v : Value} (hv : v.Clear S D L) :
    Eval.Clear K D L (fun vs : List Value => ∀ u ∈ vs, u.Clear S D L) (Eval.asList v) := by
  cases v <;> first | exact stuck | skip
  cases hv with
  | list h => exact pure h

/-- Performing an operation on a clear value, whose rest goes on from the frame the
performance left, in the world it is resumed in. -/
theorem perform (w : WriteBack) {op : Operation} {v : Value} (hv : v.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L)
      (Eval.perform (Copy.memoryWith w) op v : Eval Copy.State Value) := fun s hs =>
  ⟨hv, hs, K.refl s.2, fun
    | .value _, y, hu, hy | .error _, y, hu, hy => ⟨hu, ⟨hs.1, hy⟩, K.refl y⟩⟩

theorem forEach {body : Value → Eval Copy.State Bool}
    (hb : ∀ v, v.Clear S D L → Eval.Clear K D L (fun _ => True) (body v)) :
    ∀ vs : List Value, (∀ v ∈ vs, v.Clear S D L) →
      Eval.Clear K D L (fun _ => True) (Eval.forEach body vs)
  | [], _ => pure trivial
  | v :: vs, h => by
    unfold Eval.forEach
    refine bind (hb v (h v List.mem_cons_self)) (fun b _ => ?_)
    cases b
    · exact pure trivial
    · exact forEach hb vs fun u hu => h u (List.mem_cons_of_mem _ hu)

section

variable (w : WriteBack)

theorem withVar {x : Name} {v : Value} {m : Eval Copy.State α} (hv : v.Clear S D L)
    (hm : Eval.Clear K D L P m) :
    Eval.Clear K D L P (Eval.withVar (Copy.memoryWith w) x v m) :=
  fun s hs => (hm ((x, v) :: s.1, s.2) ⟨hs.1.cons (x := x) hv, hs.2⟩).unbind w

theorem withInit {x : Name} {init : Expr} {v : Value} {m : Eval Copy.State α}
    (hv : v.Clear S D L) (hm : Eval.Clear K D L P m) :
    Eval.Clear K D L P (Eval.withInit (Copy.memoryWith w) x init v m) := by
  have : Eval.withInit (Copy.memoryWith w) x init v m =
      Eval.withVar (Copy.memoryWith w) x v m := by
    funext s
    unfold Eval.withInit Eval.withVar Memory.bindInit
    cases init <;> rfl
  rw [this]
  exact withVar w hv hm

theorem withVars {m : Eval Copy.State α} (hm : Eval.Clear K D L P m) :
    ∀ (bs : List (Name × Value)), (∀ xv ∈ bs, xv.2.Clear S D L) →
      Eval.Clear K D L P (Eval.withVars (Copy.memoryWith w) bs m)
  | [], _ => hm
  | (x, v) :: bs, h =>
    withVar w (h (x, v) List.mem_cons_self)
      (withVars hm bs fun xv hx => h xv (List.mem_cons_of_mem _ hx))

theorem read (x : Name) :
    Eval.Clear K D L (Value.Clear S D L)
      (Eval.inspect fun s => (Copy.memoryWith w).read s x []) :=
  inspect fun _ _ hs h => Frame.Clear.read hs.1 h

theorem capture (keep : Name → Bool) :
    Eval.Clear K D L (fun c : List (Name × Value) => ∀ xv ∈ c, xv.2.Clear S D L)
      (Eval.inspect ((Copy.memoryWith w).capture · keep)) :=
  inspect fun _ _ hs h => by cases h; exact fun xv hxv => hs.1 xv (mem_of_mem_newestOf hxv)

/-- `with h { block }` lets go of the cells its dropped rests hold. -/
theorem letGo {m : Eval Copy.State α} (hm : Eval.Clear K D L P m) :
    Eval.Clear K D L P (Eval.letGo (Copy.memoryWith w) m) := fun s hs =>
  (hm s hs).letGo w _

/-- A `when` whose block has no site, where a `when` is none. -/
theorem held (hheld : S.held = false) {block : Eval Copy.State Value}
    (hb : Eval.Clear K D L (Value.Clear S D L) block) (names : List Name) (handles : List Value) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.held (Copy.memoryWith w) block names handles) := by
  unfold Eval.held
  refine bind (ofExcept (P := fun _ => True) fun _ _ => trivial) fun cells _ => ?_
  refine bind (bind (P := Value.Clear S D L) ?_ fun v hv => asList hv) fun vs hvs => ?_
  · rintro ⟨fr, x⟩ hs
    cases ht : World.take cells x with
    | error e =>
      rw [show Eval.world (Copy.memoryWith w) (fun x => (World.take cells x).map
          fun p => (Value.list p.1, p.2)) (fr, x) = .fault e (fr, x) from
        Eval.world_error (by rw [ht]; rfl)]
      exact Outcome.Clear.fault hs (K.refl x)
    | ok p =>
      rw [show Eval.world (Copy.memoryWith w) (fun x => (World.take cells x).map
          fun p => (Value.list p.1, p.2)) (fr, x) = .done (.list p.1) (fr, p.2) from
        Eval.world_ok (by rw [ht]; rfl)]
      obtain ⟨hvs, hy⟩ := (hs.2 hheld).take ht
      exact ⟨.list hvs, ⟨hs.1, fun _ => hy⟩, K.take hheld ht⟩
  · split
    · exact withVars w (fun s hs => (hb s hs).release w hheld _) _ fun _ hm =>
        hvs _ (List.of_mem_zip hm).2
    · exact stuck

end

theorem declare (D' : Decls) (R : Name) {written : List (Name × Value)}
    (hw : ∀ fv ∈ written, fv.2.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.declare D' R written) := by
  unfold Eval.declare
  split
  · split
    · rename_i fields hfields
      refine pure (.record fun fv hfv => ?_)
      obtain ⟨⟨f, τ⟩, _, ha⟩ := InPlace.Sim.mapM_mem hfields fv hfv
      simp only [Option.map_eq_some_iff] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact hw _ (mem_of_lookup hv)
    · exact stuck
  · exact stuck

end Eval.Clear

end Stilt
