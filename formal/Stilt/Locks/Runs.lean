import Stilt.Locks.Steps
import Stilt.Locks.Instances
import Stilt.InPlace.Enter
import Stilt.Selection

/-!
# Runs without a site

The evaluator's steps that run expressions keep `Eval.Clear`, given that running code
without a site of the fact does (`ClearRun`): a list of expressions, a record's fields, the
indexes of a place, a call's arguments, a `match`, an assignment, a `for` loop, a method's
function, and a call of a clear function value, whose body holds no site: a closure's by
the value, a declared function's by `Decls.SitesClosed`, instantiated or not (facts.inference).
-/

namespace Stilt

variable {S : Site} {K : S.Kept} {D : Decls} {L : List Name}

/-- Running code without a site of the fact keeps to its world. -/
def ClearRun {S : Site} (K : S.Kept) (D : Decls) (L : List Name) (run : Expr → Eval Copy.State Value) : Prop :=
  ∀ e, e.clear S D L = true → Eval.Clear K D L (Value.Clear S D L) (run e)

theorem armsClear_mem : ∀ {arms : List Arm} {arm : Arm}, armsClear S D L arms = true →
    arm ∈ arms → arm.body.clear S D L = true ∧ ∀ g, arm.guard = some g → g.clear S D L = true
  | ⟨_, _, _, _⟩ :: _, _, h, hm => by
    simp only [armsClear, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨h.1.2, fun g hg => by subst hg; exact h.1.1⟩
    · exact armsClear_mem h.2 hm

namespace Eval.Clear

variable {run : Expr → Eval Copy.State Value} (h : ClearRun K D L run)
include h

theorem list : ∀ (es : List Expr), exprsClear S D L es = true →
    Eval.Clear K D L (fun vs : List Value => ∀ v ∈ vs, v.Clear S D L) (Eval.list run es)
  | [], _ => pure (by simp)
  | e :: es, hes => by
    simp only [exprsClear, Bool.and_eq_true] at hes
    refine bind (h e hes.1) (fun v hv => bind (list es hes.2) (fun vs hvs => pure fun u hu => ?_))
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv
    · exact hvs u hu

theorem fields : ∀ (fs : List (Name × Expr)), fieldsClear S D L fs = true →
    Eval.Clear K D L (fun ws : List (Name × Value) => ∀ fv ∈ ws, fv.2.Clear S D L)
      (Eval.fields run fs)
  | [], _ => pure (by simp)
  | (f, e) :: fs, hfs => by
    simp only [fieldsClear, Bool.and_eq_true] at hfs
    refine bind (h e hfs.1) (fun v hv => bind (fields fs hfs.2) (fun ws hws => pure fun fv hfv => ?_))
    rcases List.mem_cons.1 hfv with rfl | hfv
    · exact hv
    · exact hws fv hfv

theorem path : ∀ (ps : List Projection), pathClear S D L ps = true →
    Eval.Clear K D L (fun _ => True) (Eval.path run ps)
  | [], _ => pure trivial
  | .field _ :: ps, hps => by
    simp only [pathClear] at hps
    exact bind (path ps hps) (fun _ _ => pure trivial)
  | .index i :: ps, hps => by
    simp only [pathClear, Bool.and_eq_true] at hps
    exact bind (bind (h i hps.1) (fun _ _ => asInt))
      (fun _ _ => bind (path ps hps.2) (fun _ _ => pure trivial))

theorem args : ∀ (as : List Arg), argsClear S D L as = true →
    Eval.Clear K D L (fun passed : List Passed => ∀ q ∈ passed, q.Clear S D L)
      (Eval.args run as)
  | [], _ => pure (by simp)
  | .value e :: as, has => by
    simp only [argsClear, Bool.and_eq_true] at has
    refine bind (h e has.1) (fun v hv => bind (args as has.2) (fun ps hps => pure fun q hq => ?_))
    rcases List.mem_cons.1 hq with rfl | hq
    · cases e <;> exact hv
    · exact hps q hq
  | .inout ⟨x, projections⟩ :: as, has => by
    simp only [argsClear, Bool.and_eq_true] at has
    refine bind (path h projections has.1) (fun _ _ =>
      bind (args as has.2) (fun ps hps => pure fun q hq => ?_))
    rcases List.mem_cons.1 hq with rfl | hq
    · trivial
    · exact hps q hq

theorem select (w : WriteBack) {arms : List Arm} (harms : armsClear S D L arms = true)
    {v : Value} (hv : v.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.select (Copy.memoryWith w) run arms v) := by
  refine Eval.select_of (Eval.Clear K D L (Value.Clear S D L)) (.inl stuck) (.inl stuck)
    (fun arm ha _ us hm _ => ?_) fun arm ha g hg us hu _ m hm => ?_
  · exact withVars w (h _ (armsClear_mem harms ha).1) _ fun xv hxv =>
      arm.pattern.matchOn_parts Value.Clear.passesToParts hv hm xv.2 (List.of_mem_zip hxv).2
  · obtain ⟨hb, hgs⟩ := armsClear_mem harms ha
    obtain ⟨q, -, hq⟩ := Pattern.mem_ways hu
    have hparts : ∀ xv ∈ arm.binders.zip us, xv.2.Clear S D L := fun xv hxv =>
      q.matchOn_parts Value.Clear.passesToParts hv hq xv.2 (List.of_mem_zip hxv).2
    exact bind (withVars w (bind (h g (hgs g hg)) fun _ _ => asBool) _ hparts)
      fun b _ => ite b (withVars w (h _ hb) _ hparts) hm

theorem assign (w : WriteBack) (x : Name) {ps : List Projection} (hps : pathClear S D L ps = true)
    {value : Expr} (hv : value.clear S D L = true) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.assign (Copy.memoryWith w) run x ps value) :=
  bind (path h ps hps) (fun _ _ => bind (h value hv) (fun _ hw =>
    bind (update fun _ _ hs h' => by
      obtain ⟨_, hfr, rfl⟩ := Frames.withWorld_write_ok _ h'
      exact ⟨Frame.Clear.write hs hw hfr, rfl⟩)
      (fun _ _ => pure .unit)))

theorem loop (w : WriteBack) (x : Name) {e body : Expr} (he : e.clear S D L = true)
    (hb : body.clear S D L = true) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.loop (Copy.memoryWith w) run x e body) :=
  bind (bind (h e he) (fun _ hv => asList hv))
    (fun vs hvs => bind (forEach (fun _ hv => withVar w hv (turn (h body hb))) vs hvs)
      (fun _ _ => pure .unit))

end Eval.Clear

end Stilt
