import Stilt.Recovery.Running

/-!
# What a run writes stays written

`After w x`: the output and the standard error of the world `x` continue those of `w`.
`AllAfter w o`: every state that the outcome `o` carries has a world after `w`, and so has the rest
of each performance, after the world it is resumed in. Each step of the evaluator keeps it, since
nothing takes back what is written. `Stilt.Recovery.Stopping` uses it to say how far a run has gone
where it reaches a body with an error.
-/

namespace Stilt.Recovery

variable {τ α β : Type}

/-- The output and the standard error of `x` continue those of `w`. -/
def After (w x : World) : Prop := (∃ t, x.out = w.out ++ t) ∧ ∃ t, x.err = w.err ++ t

namespace After

variable {w x y : World}

theorem refl (w : World) : After w w := ⟨⟨"", by simp⟩, "", by simp⟩

theorem trans : After w x → After x y → After w y
  | ⟨⟨a, ha⟩, b, hb⟩, ⟨⟨c, hc⟩, d, hd⟩ =>
    ⟨⟨a ++ c, by rw [hc, ha, String.append_assoc]⟩, b ++ d, by rw [hd, hb, String.append_assoc]⟩

theorem of_eq (ho : x.out = w.out) (he : x.err = w.err) : After w x :=
  ⟨⟨"", by simp [ho]⟩, "", by simp [he]⟩

/-- An operation on the world writes after what is written. -/
theorem worldOp {k : WorldOp} {vs : List Value} {v : Value} (h : k.run vs w = .ok (v, x)) :
    After w x := by
  unfold WorldOp.run at h
  split at h
  · cases h; exact ⟨⟨_, by simp only [String.append_assoc]; rfl⟩, "", by simp⟩
  · cases h; exact ⟨⟨"", by simp⟩, _, by simp only [String.append_assoc]; rfl⟩
  all_goals first | cases h; exact of_eq rfl rfl | cases h

theorem op {o : Op} {vs : List Value} {v : Value} (h : o.run vs w = .ok (v, x)) : After w x := by
  by_cases ho : ∃ k, o = .world k
  · obtain ⟨k, rfl⟩ := ho; exact worldOp h
  · rw [Op.run_of_ne (fun k hk => ho ⟨k, hk⟩)] at h
    cases ha : o.apply vs with
    | ok u => rw [ha] at h; cases h; exact refl _
    | error e => rw [ha] at h; cases h

theorem take {hs : List (Ty × Nat)} {vs : List Value} (h : World.take hs w = .ok (vs, x)) :
    After w x := by
  have keep : ∀ (hs : List (Ty × Nat)) (w : World), After w
      (hs.foldl (fun x h => x.modify h fun c => { c with held := true }) w) := by
    intro hs
    induction hs with
    | nil => exact refl
    | cons h hs ih => exact fun w => trans (of_eq rfl rfl) (ih _)
  unfold World.take at h
  split at h
  · split at h
    · cases h; exact keep hs w
    · cases h
  · cases h

/-- Putting values back in their cells writes nothing. -/
theorem _root_.Stilt.Recovery.putBack_output {F : Frames τ} {held : Bool} :
    ∀ {cells : List (Name × Ty × Nat)} {s s' : τ × World},
      F.withWorld.putBack held cells s = .ok s' → s'.2.out = s.2.out ∧ s'.2.err = s.2.err
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | (x, c) :: rest, (fr, w), s', h => by
    simp only [Memory.putBack] at h
    cases hr : F.withWorld.read (fr, w) x [] with
    | error e => rw [hr] at h; cases h
    | ok v =>
      rw [hr] at h
      exact putBack_output (s := (fr, w.put c v held)) h

theorem putBack {F : Frames τ} {held : Bool} {cells : List (Name × Ty × Nat)} {s s' : τ × World}
    (h : F.withWorld.putBack held cells s = .ok s') : After s.2 s'.2 :=
  of_eq (putBack_output h).1 (putBack_output h).2

end After

/-- Every state that `o` carries has a world after `w`, and the rest of each performance has worlds
after the one that it is resumed in. -/
def AllAfter (w : World) : Outcome (τ × World) α → Prop
  | .done _ s | .raised _ s | .jumped _ s | .ended _ s => After w s.2
  | .performed _ _ s k => After w s.2 ∧ ∀ w' v x, After w' x → AllAfter w' (k v x)
  | .outOfFuel | .stuck => True

namespace AllAfter

variable {F : Frames τ}

/-- Only what is written of `w` matters. -/
theorem congr {w x : World} (ho : x.out = w.out) (he : x.err = w.err) :
    ∀ {o : Outcome (τ × World) α}, AllAfter w o → AllAfter x o
  | .done .., h | .raised .., h | .jumped .., h | .ended .., h => by
    simpa only [AllAfter, After, ho, he] using h
  | .performed .., ⟨h, hk⟩ => ⟨by simpa only [After, ho, he] using h, hk⟩
  | .outOfFuel, h | .stuck, h => h

theorem fault {w : World} {f : Fault} {s : τ × World} (h : After w s.2) :
    AllAfter w (.fault f s : Outcome (τ × World) α) := by
  cases f
  · exact h
  · trivial

theorem bind {f : α → τ × World → Outcome (τ × World) β}
    (hf : ∀ w a s, After w s.2 → AllAfter w (f a s)) :
    ∀ {w : World} {o : Outcome (τ × World) α}, AllAfter w o → AllAfter w (o.bind f)
  | _, .done a s, h => hf _ a s h
  | _, .raised .., h | _, .jumped .., h | _, .ended .., h => h
  | _, .performed .., ⟨h, hk⟩ => ⟨h, fun _ v x hx => bind hf (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem handle {f : Value → τ × World → Outcome (τ × World) α}
    (hf : ∀ w e s, After w s.2 → AllAfter w (f e s)) :
    ∀ {w : World} {o : Outcome (τ × World) α}, AllAfter w o → AllAfter w (o.handle f)
  | _, .raised e s, h => hf _ e s h
  | _, .done .., h | _, .jumped .., h | _, .ended .., h => h
  | _, .performed .., ⟨h, hk⟩ => ⟨h, fun _ v x hx => handle hf (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem turn : ∀ {w : World} {o : Outcome (τ × World) Value}, AllAfter w o → AllAfter w o.turn
  | _, .done .., h | _, .raised .., h | _, .ended .., h => h
  | _, .jumped .brk _, h | _, .jumped .cont _, h | _, .jumped (.ret _) _, h => h
  | _, .performed .., ⟨h, hk⟩ => ⟨h, fun _ v x hx => turn (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem unbind : ∀ {w : World} {o : Outcome (τ × World) α},
    AllAfter w o → AllAfter w (o.unbind F.withWorld)
  | _, .done _ (_, _), h | _, .raised _ (_, _), h | _, .jumped _ (_, _), h
  | _, .ended _ (_, _), h => h
  | _, .performed _ _ (_, _) _, ⟨h, hk⟩ => ⟨h, fun _ v x hx => unbind (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

/-- Ending a call gives an outcome in the callee's world, whether or not its `inout` arguments
can be written back. -/
theorem leaveCall {bound : List (Name × Passed)} {s : τ × World} :
    ∀ {w : World} {o : Outcome (τ × World) Value},
      AllAfter w o → AllAfter w (o.leaveCall F.withWorld bound s)
  | _, .done _ s', h | _, .raised _ s', h | _, .ended _ s', h | _, .jumped (.ret _) s', h => by
    rw [Outcome.leaveCall, Frames.withWorld_leave]
    cases F.leave s.1 s'.1 bound with
    | ok => exact h
    | error => exact fault h
  | _, .jumped .brk _, _ | _, .jumped .cont _, _ => trivial
  | _, .performed op u s' k, ⟨h, hk⟩ => by
    rw [Outcome.leaveCall, Frames.withWorld_leave]
    cases F.leave s.1 s'.1 bound with
    | ok => exact ⟨h, fun _ v x hx => leaveCall (hk _ v x hx)⟩
    | error => exact fault h
  | _, .outOfFuel, h | _, .stuck, h => h

theorem lift {s : τ × World} :
    ∀ {w : World} {o : Outcome (τ × World) α}, AllAfter w o → AllAfter w (o.lift F.withWorld s)
  | _, .done _ (_, _), h | _, .raised _ (_, _), h | _, .jumped _ (_, _), h
  | _, .ended _ (_, _), h => h
  | _, .performed _ _ (_, _) _, ⟨h, hk⟩ => ⟨h, fun _ v x hx => lift (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem answer {f : Answer → τ × World → Outcome (τ × World) β}
    (hf : ∀ w a s, After w s.2 → AllAfter w (f a s)) :
    ∀ {w : World} {o : Outcome (τ × World) Value}, AllAfter w o → AllAfter w (o.answer f)
  | _, .done a s, h => hf _ (.value a) s h
  | _, .raised e s, h => hf _ (.error e) s h
  | _, .jumped .., h | _, .ended .., h => h
  | _, .performed .., ⟨h, hk⟩ => ⟨h, fun _ v x hx => answer hf (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem runBody {resume : Answer → World → Outcome (τ × World) Value}
    (hr : ∀ w u x, After w x → AllAfter w (resume u x)) :
    ∀ {w : World} {resumed : Bool} {o : Outcome (τ × World) Value},
      AllAfter w o → AllAfter w (o.runBody F.withWorld resume resumed)
  | _, true, .raised .., h => h
  | _, false, .raised e s, h => hr _ (.error e) s.2 h
  | _, _, .done .., h | _, _, .jumped .., h | _, _, .ended .., h => h
  | w, _, .performed op u s k, ⟨h, hk⟩ => by
    unfold Outcome.runBody
    split
    · exact bind (fun w r s' hs' => lift (runBody hr (hk w (.value r) s'.2 hs'))) (hr w (.value u) s.2 h)
    · exact ⟨h, fun _ v x hx => runBody hr (hk _ v x hx)⟩
  | _, _, .outOfFuel, h | _, _, .stuck, h => h

theorem handleWith {effect : Name} {control : Bool} {hv : Value}
    {call : Value → Value → τ × World → Outcome (τ × World) Value}
    (hc : ∀ w c v s, After w s.2 → AllAfter w (call c v s)) :
    ∀ {w : World} {o : Outcome (τ × World) Value}, AllAfter w o →
      AllAfter w (o.handleWith F.withWorld effect control hv call)
  | _, .done .., h | _, .raised .., h | _, .jumped .., h | _, .ended .., h => h
  | w, .performed op u s k, ⟨h, hk⟩ => by
    unfold Outcome.handleWith
    split
    · cases hv.clause? op.name with
      | none => trivial
      | some c =>
        dsimp only
        split
        · exact runBody (fun w u x hx => handleWith hc (hk w u x hx)) (hc w c u s h)
        · exact answer (fun w r s' hs' => handleWith hc (hk w r s'.2 hs')) (hc w c u s h)
    · exact ⟨h, fun _ v x hx => handleWith hc (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

/-- An outcome after the values of a `when` are put back. -/
theorem after {w : World} {held : Bool} {cells : List (Name × Ty × Nat)} {s : τ × World}
    {o : τ × World → Outcome (τ × World) α} (ho : ∀ t, After w t.2 → AllAfter w (o t))
    (h : After w s.2) : AllAfter w (Outcome.after (F.withWorld.putBack held cells) s o) := by
  unfold Outcome.after
  split
  · rename_i t ht; exact ho t (h.trans (.putBack ht))
  · exact fault h

theorem release {cells : List (Name × Ty × Nat)} :
    ∀ {w : World} {o : Outcome (τ × World) α}, AllAfter w o →
      AllAfter w (o.release F.withWorld cells)
  | _, .done .., h | _, .raised .., h | _, .jumped .., h | _, .ended .., h =>
    after (fun _ ht => ht) h
  | _, .performed .., ⟨h, hk⟩ =>
    after (fun _ ht => ⟨ht, fun _ v x hx => release (hk _ v x hx)⟩) h
  | _, .outOfFuel, h | _, .stuck, h => h

theorem letGo {before : World} :
    ∀ {w : World} {o : Outcome (τ × World) α}, AllAfter w o →
      AllAfter w (o.letGo F.withWorld before)
  | _, .done _ (_, _), h | _, .raised _ (_, _), h | _, .jumped _ (_, _), h
  | _, .ended _ (_, _), h => h
  | _, .performed .., ⟨h, hk⟩ => ⟨h, fun _ v x hx => letGo (hk _ v x hx)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

theorem leaveBody {w : World} :
    ∀ {o : Outcome (τ × World) Value}, AllAfter w o → AllAfter w o.leaveBody
  | .done .., h | .raised .., h | .ended .., h => h
  | .jumped .brk _, h | .jumped .cont _, h | .jumped (.ret _) _, h => h
  | .performed .., _ => trivial
  | .outOfFuel, h | .stuck, h => h

end AllAfter

end Stilt.Recovery
