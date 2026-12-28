import Stilt.Recovery.Writing

/-!
# A run that reaches a body with an error stops there

`Stops F o' o`: `o'`, the outcome of a program with errors, is the outcome `o` of a program whose
bodies in `B` are any others, or it stopped at one of those bodies: it panicked, and `o` goes on
from what `o'` has written. `eval_stops` proves it of every expression. `Stilt.Recovery.Reached`
draws the consequences for programs.

A panic ends each call and each `when` around it, which writes `inout` arguments and the values of
cells back. Where one can't be written back, the outcome is the fault of that write instead of the
panic (`Loses`). It can't happen to a program that type soundness and exclusivity hold of, which
is not proved here.
-/

namespace Stilt.Recovery

variable {τ α β : Type}

/-- `f` is a fault of frames that can't write an `inout` argument back at the end of a call, or read
the variable that a `when` puts back in its cell. -/
def Loses (F : Frames τ) (f : Fault) : Prop :=
  (∃ s s' bound, F.leave s s' bound = .error f) ∨ ∃ s x, F.read s x [] = .error f

/-- The end of a run that stopped at a body with an error: a panic with `check-error`, or a write
on the way out of a call or of a `when` that failed. -/
def Stopped (F : Frames τ) : Ending → Prop
  | .panic k => k = .checkError ∨ Loses F (.panic k)
  | .raisedAfterResume => False

/-- The first outcome stopped at a body with an error (`Stopped`), and every state of `o` continues
what it wrote. -/
def Halts (F : Frames τ) (o : Outcome (τ × World) α) : Outcome (τ × World) α → Prop
  | .ended why s => Stopped F why ∧ AllAfter s.2 o
  | .stuck => Loses F .stuck
  | _ => False

/-- The outcome of a program with errors is the other program's, or stopped at one of the bodies in
which they differ, in the rest of each performance too. -/
def Stops (F : Frames τ) : Outcome (τ × World) α → Outcome (τ × World) α → Prop
  | .performed op v s k, o => ∃ k', o = .performed op v s k' ∧ ∀ u x, Stops F (k u x) (k' u x)
  | o', o => o = o' ∨ Halts F o o'

namespace Stops

variable {F : Frames τ}

theorem refl : ∀ o : Outcome (τ × World) α, Stops F o o
  | .done .. | .raised .. | .jumped .. | .ended .. | .outOfFuel | .stuck => .inl rfl
  | .performed _ _ _ k => ⟨k, rfl, fun u x => refl (k u x)⟩

theorem fault {f : Fault} {s : τ × World} {o : Outcome (τ × World) α} (hf : Loses F f)
    (h : AllAfter s.2 o) : Stops F (.fault f s) o := by
  cases f
  · exact .inr ⟨.inr hf, h⟩
  · exact .inr hf

/-- Proves a case of a lemma on `Stops` for an outcome that isn't a performance: the same outcome
stays the same, and one that stopped is carried on by the lemma on `AllAfter`. -/
local macro "carried " h:ident t:term : tactic => `(tactic|
  (rcases $h:ident with same | stopped
   · subst same; exact .inl rfl
   · first
     | exact False.elim stopped
     | exact .inr stopped
     | exact .inr ⟨And.left stopped, $t (And.right stopped)⟩))

theorem bind {f' f : α → τ × World → Outcome (τ × World) β} (hf : ∀ a s, Stops F (f' a s) (f a s))
    (hw : ∀ w a s, After w s.2 → AllAfter w (f a s)) {o' o : Outcome (τ × World) α}
    (h : Stops F o' o) : Stops F (o'.bind f') (o.bind f) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | done a s =>
    rcases h with rfl | h
    · exact hf a s
    · exact h.elim
  | _ => carried h (AllAfter.bind hw)

theorem handle {f' f : Value → τ × World → Outcome (τ × World) α}
    (hf : ∀ a s, Stops F (f' a s) (f a s)) (hw : ∀ w a s, After w s.2 → AllAfter w (f a s))
    {o' o : Outcome (τ × World) α} (h : Stops F o' o) : Stops F (o'.handle f') (o.handle f) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | raised a s =>
    rcases h with rfl | h
    · exact hf a s
    · exact h.elim
  | _ => carried h (AllAfter.handle hw)

theorem turn {o' o : Outcome (τ × World) Value} (h : Stops F o' o) : Stops F o'.turn o.turn := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | jumped j s =>
    rcases h with rfl | h
    · exact refl _
    · exact h.elim
  | _ => carried h AllAfter.turn

theorem unbind {o' o : Outcome (τ × World) α} (h : Stops F o' o) :
    Stops F (o'.unbind F.withWorld) (o.unbind F.withWorld) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | _ => carried h AllAfter.unbind

/-- Ending a call keeps the relation: a panic that can't write an `inout` argument back ends with
that fault. -/
theorem leaveCall {bound : List (Name × Passed)} {s : τ × World} {o' o : Outcome (τ × World) Value}
    (h : Stops F o' o) :
    Stops F (o'.leaveCall F.withWorld bound s) (o.leaveCall F.withWorld bound s) := by
  induction o' generalizing o with
  | performed op v s' k ih =>
    obtain ⟨k', rfl, hk⟩ := h
    simp only [Outcome.leaveCall, Frames.withWorld_leave]
    cases F.leave s.1 s'.1 bound with
    | ok => exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
    | error => exact refl _
  | ended k s' =>
    rcases h with rfl | ⟨hk, h⟩
    · exact refl _
    · have h := AllAfter.leaveCall (F := F) (bound := bound) (s := s) h
      simp only [Outcome.leaveCall, Frames.withWorld_leave]
      cases hl : F.leave s.1 s'.1 bound with
      | ok fr => exact .inr ⟨hk, h⟩
      | error e => exact fault (.inl ⟨_, _, _, hl⟩) h
  | stuck =>
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr h
  | _ =>
    rcases h with rfl | h
    · exact refl _
    · exact h.elim

theorem lift {s : τ × World} {o' o : Outcome (τ × World) α} (h : Stops F o' o) :
    Stops F (o'.lift F.withWorld s) (o.lift F.withWorld s) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | _ => carried h AllAfter.lift

theorem answer {f' f : Answer → τ × World → Outcome (τ × World) β}
    (hf : ∀ a s, Stops F (f' a s) (f a s)) (hw : ∀ w a s, After w s.2 → AllAfter w (f a s))
    {o' o : Outcome (τ × World) Value} (h : Stops F o' o) : Stops F (o'.answer f') (o.answer f) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | done a s =>
    rcases h with rfl | h
    · exact hf (.value a) s
    · exact h.elim
  | raised e s =>
    rcases h with rfl | h
    · exact hf (.error e) s
    · exact h.elim
  | _ => carried h (AllAfter.answer hw)

theorem runBody {resume' resume : Answer → World → Outcome (τ × World) Value}
    (hr : ∀ u x, Stops F (resume' u x) (resume u x))
    (hw : ∀ w u x, After w x → AllAfter w (resume u x)) {w : World}
    {o' o : Outcome (τ × World) Value} {resumed : Bool} (ho : AllAfter w o) (h : Stops F o' o) :
    Stops F (o'.runBody F.withWorld resume' resumed) (o.runBody F.withWorld resume resumed) := by
  induction o' generalizing o w resumed with
  | performed op u s k ih =>
    obtain ⟨k', rfl, hk⟩ := h
    obtain ⟨_, ho⟩ := ho
    unfold Outcome.runBody
    split
    · exact bind (fun r s' => lift (ih (.value r) _ (ho _ _ _ (.refl _)) (hk _ _)))
        (fun w r s' hs' => (AllAfter.runBody hw (ho w _ s'.2 hs')).lift) (hr _ _)
    · exact ⟨_, rfl, fun u x => ih u x (ho _ u x (.refl _)) (hk u x)⟩
  | raised e s =>
    rcases h with rfl | h
    · unfold Outcome.runBody
      split
      · exact .inl rfl
      · exact hr _ _
    · exact h.elim
  | _ => carried h (AllAfter.runBody hw)

theorem handleWith {effect : Name} {control : Bool} {hv : Value}
    {call' call : Value → Value → τ × World → Outcome (τ × World) Value}
    (hc : ∀ c v s, Stops F (call' c v s) (call c v s))
    (hw : ∀ w c v s, After w s.2 → AllAfter w (call c v s)) {w : World}
    {o' o : Outcome (τ × World) Value} (ho : AllAfter w o) (h : Stops F o' o) :
    Stops F (o'.handleWith F.withWorld effect control hv call')
      (o.handleWith F.withWorld effect control hv call) := by
  induction o' generalizing o w with
  | performed op u s k ih =>
    obtain ⟨k', rfl, hk⟩ := h
    obtain ⟨_, ho⟩ := ho
    unfold Outcome.handleWith
    split
    · cases hv.clause? op.name with
      | none => exact .inl rfl
      | some c =>
        dsimp only
        split
        · exact runBody (fun u x => ih u x (ho _ u x (.refl _)) (hk u x))
            (fun w u x hx => .handleWith hw (ho w u x hx)) (hw s.2 c u s (.refl _)) (hc c u s)
        · exact answer (fun r s' => ih r _ (ho _ r _ (.refl _)) (hk r _))
            (fun w r s' hs' => .handleWith hw (ho w r s'.2 hs')) (hc c u s)
    · exact ⟨_, rfl, fun u x => ih u x (ho _ u x (.refl _)) (hk u x)⟩
  | _ => carried h (AllAfter.handleWith hw)

theorem after {held : Bool} {cells : List (Name × Ty × Nat)} {s : τ × World}
    {f' f : τ × World → Outcome (τ × World) α} (hf : ∀ t, Stops F (f' t) (f t)) :
    Stops F (Outcome.after (F.withWorld.putBack held cells) s f')
      (Outcome.after (F.withWorld.putBack held cells) s f) := by
  unfold Outcome.after
  split
  · exact hf _
  · exact refl _

theorem loses_putBack {held : Bool} :
    ∀ {cells : List (Name × Ty × Nat)} {s : τ × World} {e : Fault},
    F.withWorld.putBack held cells s = .error e → Loses F e
  | [], _, _, h => by cases h
  | (x, c) :: rest, (fr, w), e, h => by
    simp only [Memory.putBack] at h
    cases hr : F.withWorld.read (fr, w) x [] with
    | error e' => rw [hr] at h; cases h; exact .inr ⟨fr, x, hr⟩
    | ok v => rw [hr] at h; exact loses_putBack h

theorem release {cells : List (Name × Ty × Nat)} {o' o : Outcome (τ × World) α} (h : Stops F o' o) :
    Stops F (o'.release F.withWorld cells) (o.release F.withWorld cells) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h
    exact after fun t => ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | ended k s =>
    rcases h with rfl | ⟨hk, h⟩
    · exact refl _
    · have h := AllAfter.release (F := F) (cells := cells) h
      simp only [Outcome.release, Outcome.after]
      cases hp : F.withWorld.putBack false cells s with
      | ok t => exact .inr ⟨hk, h.congr (putBack_output hp).1 (putBack_output hp).2⟩
      | error e => exact fault (loses_putBack hp) h
  | stuck =>
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr h
  | _ =>
    rcases h with rfl | h
    · exact refl _
    · exact h.elim

/-- Letting cells go writes nothing. -/
theorem writes_letGo {before : World} {s : τ × World} {o : Outcome (τ × World) α}
    (h : AllAfter s.2 o) :
    AllAfter (F.withWorld.setWorld s (before.letGo (F.withWorld.world s))).2
      (o.letGo F.withWorld before) :=
  AllAfter.congr (w := s.2) (x := (F.withWorld.setWorld s (before.letGo (F.withWorld.world s))).2)
    rfl rfl (AllAfter.letGo (F := F) (before := before) h)

theorem letGo {before : World} {o' o : Outcome (τ × World) α} (h : Stops F o' o) :
    Stops F (o'.letGo F.withWorld before) (o.letGo F.withWorld before) := by
  induction o' generalizing o with
  | performed op v s k ih =>
    obtain ⟨k', rfl, hk⟩ := h; exact ⟨_, rfl, fun u x => ih u x (hk u x)⟩
  | _ => carried h writes_letGo

end Stops

/-! ## Steps -/

/-- The step `m'` of a program with errors gives the outcome of `m`, or stops at a body with an
error, and what `m` writes comes after what is written. -/
structure Follows (F : Frames τ) (m' m : Eval (τ × World) α) : Prop where
  stops : ∀ s, Stops F (m' s) (m s)
  writes : ∀ w s, After w s.2 → AllAfter w (m s)

namespace Follows

variable {F : Frames τ}

theorem same {m : Eval (τ × World) α} (h : ∀ w s, After w s.2 → AllAfter w (m s)) : Follows F m m :=
  ⟨fun _ => .refl _, h⟩

theorem pure (a : α) : Follows F (Pure.pure a) (Pure.pure a) := same fun _ _ h => h

theorem fail (f : Fault) : Follows F (Eval.fail f : Eval (τ × World) α) (Eval.fail f) :=
  same fun _ _ h => .fault h

theorem ofExcept (x : Except Fault α) : Follows F (Eval.ofExcept x) (Eval.ofExcept x) :=
  same fun _ _ h => by
    cases x
    · exact .fault h
    · exact h

theorem inspect (f : τ × World → Except Fault α) : Follows F (Eval.inspect f) (Eval.inspect f) :=
  same fun w s h => (ofExcept (F := F) (f s)).writes w s h

theorem write (x : Name) (p : Path) (v : Value) :
    Follows F (Eval.update fun s => F.withWorld.write s x p v)
      (Eval.update fun s => F.withWorld.write s x p v) :=
  same fun w s h => by
    simp only [Eval.update, Frames.withWorld_write]
    cases F.write s.1 x p v
    · exact .fault h
    · exact h

theorem world {f : World → Except Fault (Value × World)}
    (hf : ∀ w v x, f w = .ok (v, x) → After w x) :
    Follows F (Eval.world F.withWorld f) (Eval.world F.withWorld f) :=
  same fun w (fr, x) h => by
    cases hx : f x with
    | ok p => obtain ⟨v, y⟩ := p; rw [Eval.world_ok hx]; exact h.trans (hf _ _ _ hx)
    | error e => rw [Eval.world_error hx]; exact .fault h

theorem perform (op : Operation) (v : Value) :
    Follows F (Eval.perform F.withWorld op v) (Eval.perform F.withWorld op v) :=
  same fun _ _ h => ⟨h, fun
    | _, .value _, _, hx => hx
    | _, .error _, _, hx => hx⟩

theorem asInt (v : Value) : Follows F (Eval.asInt v) (Eval.asInt v) := by
  cases v <;> first | exact pure _ | exact fail _

theorem asBool (v : Value) : Follows F (Eval.asBool v) (Eval.asBool v) := by
  cases v <;> first | exact pure _ | exact fail _

theorem asList (v : Value) : Follows F (Eval.asList v) (Eval.asList v) := by
  cases v <;> first | exact pure _ | exact fail _

theorem bind {m' m : Eval (τ × World) α} {f' f : α → Eval (τ × World) β} (hm : Follows F m' m)
    (hf : ∀ a, Follows F (f' a) (f a)) : Follows F (m' >>= f') (m >>= f) :=
  ⟨fun s => (hm.stops s).bind (fun a => (hf a).stops) fun w a => (hf a).writes w,
    fun w s h => (hm.writes w s h).bind fun w a => (hf a).writes w⟩

theorem ite (b : Bool) {m₁' m₁ m₂' m₂ : Eval (τ × World) α} (h₁ : Follows F m₁' m₁)
    (h₂ : Follows F m₂' m₂) : Follows F (if b then m₁' else m₂') (if b then m₁ else m₂) := by
  cases b
  · exact h₂
  · exact h₁

theorem withVar (x : Name) (v : Value) {m' m : Eval (τ × World) α} (hm : Follows F m' m) :
    Follows F (Eval.withVar F.withWorld x v m') (Eval.withVar F.withWorld x v m) :=
  ⟨fun _ => (hm.stops _).unbind,
    fun w s h => AllAfter.unbind (F := F) (hm.writes w (F.withWorld.bind s x v) h)⟩

theorem bindInit_world (s : τ × World) (x : Name) (init : Expr) (v : Value) :
    (F.withWorld.bindInit s x init v).2 = s.2 := by
  cases init <;> rfl

theorem withInit (x : Name) (init : Expr) (v : Value) {m' m : Eval (τ × World) α}
    (hm : Follows F m' m) :
    Follows F (Eval.withInit F.withWorld x init v m') (Eval.withInit F.withWorld x init v m) :=
  ⟨fun _ => (hm.stops _).unbind,
    fun w s h => (hm.writes w _ ((bindInit_world (F := F) s x init v).symm ▸ h)).unbind⟩

theorem withVars {m' m : Eval (τ × World) α} (hm : Follows F m' m) : ∀ bindings,
    Follows F (Eval.withVars F.withWorld bindings m') (Eval.withVars F.withWorld bindings m)
  | [] => hm
  | (x, v) :: bindings => withVar x v (withVars hm bindings)

theorem handle {m' m : Eval (τ × World) α} {f' f : Value → Eval (τ × World) α}
    (hm : Follows F m' m) (hf : ∀ e, Follows F (f' e) (f e)) :
    Follows F (Eval.handle m' f') (Eval.handle m f) :=
  ⟨fun s => (hm.stops s).handle (fun a => (hf a).stops) fun w a => (hf a).writes w,
    fun w s h => (hm.writes w s h).handle fun w a => (hf a).writes w⟩

theorem turn {m' m : Eval (τ × World) Value} (hm : Follows F m' m) :
    Follows F (Eval.turn m') (Eval.turn m) :=
  ⟨fun s => (hm.stops s).turn, fun w s h => (hm.writes w s h).turn⟩

theorem release (cells : List (Name × Ty × Nat)) {m' m : Eval (τ × World) α}
    (hm : Follows F m' m) :
    Follows F (Eval.release F.withWorld cells m') (Eval.release F.withWorld cells m) :=
  ⟨fun s => (hm.stops s).release, fun w s h => (hm.writes w s h).release⟩

theorem forEach {body' body : Value → Eval (τ × World) Bool}
    (h : ∀ v, Follows F (body' v) (body v)) :
    ∀ vs, Follows F (Eval.forEach body' vs) (Eval.forEach body vs)
  | [] => pure _
  | v :: vs => bind (h v) fun b => ite b (forEach h vs) (pure _)

theorem invoke (captured : List (Name × Value)) (params : List Param) (args : List Passed)
    {body' body : Eval (τ × World) Value} (h : Follows F body' body) :
    Follows F (Eval.invoke F.withWorld captured params args body')
      (Eval.invoke F.withWorld captured params args body) := by
  constructor
  · intro s
    unfold Eval.invoke
    split
    · exact .refl _
    · split
      · exact .refl _
      · exact (h.stops _).leaveCall
  · intro w s hs
    unfold Eval.invoke
    split
    · trivial
    · split
      · exact .fault hs
      · rename_i callee he
        obtain ⟨fr, _, rfl⟩ := Frames.withWorld_enter_ok F he
        exact AllAfter.leaveCall (h.writes w (fr, s.2) hs)

end Follows

end Stilt.Recovery
