import Stilt.Fuel

/-!
# A run that is another's unless it is stuck

`Outcome.UnlessStuck` orders outcomes as `Outcome.Below` does, with a stuck run in the place of one
out of fuel. Each combinator of the evaluator keeps it. `Stilt.Staging.Linking` compares with it the
runs of a program and of a part of its functions, where a call of a missing function is stuck.
-/

namespace Stilt

variable {σ α β : Type}

/-- `o` is `o'` unless it is stuck: a performance is one of the same operation, argument and state,
whose rest, resumed with any value, is the other's unless it is stuck. -/
def Outcome.UnlessStuck : Outcome σ α → Outcome σ α → Prop
  | .stuck, _ => True
  | .done a s, o' => o' = .done a s
  | .raised e s, o' => o' = .raised e s
  | .jumped j s, o' => o' = .jumped j s
  | .ended k s, o' => o' = .ended k s
  | .performed op v s k, .performed op' v' s' k' =>
    op = op' ∧ v = v' ∧ s = s' ∧ ∀ w x, (k w x).UnlessStuck (k' w x)
  | .performed .., _ => False
  | .outOfFuel, o' => o' = .outOfFuel

theorem Outcome.UnlessStuck.refl : ∀ o : Outcome σ α, o.UnlessStuck o
  | .done .. | .raised .. | .jumped .. | .ended .. | .outOfFuel | .stuck => by
    simp [Outcome.UnlessStuck]
  | .performed _ _ _ k => ⟨rfl, rfl, rfl, fun w x => Outcome.UnlessStuck.refl (k w x)⟩

/-- The three ways to be another outcome unless stuck. -/
theorem Outcome.UnlessStuck.cases {o o' : Outcome σ α} (h : o.UnlessStuck o') :
    o = .stuck ∨ o = o' ∨
      ∃ op v s k k', o = .performed op v s k ∧ o' = .performed op v s k' ∧
        ∀ w x, (k w x).UnlessStuck (k' w x) := by
  cases o with
  | stuck => exact .inl rfl
  | performed op v s k =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact .inr (.inr ⟨_, _, _, _, _, rfl, rfl, hk⟩)
    | _ => exact h.elim
  | _ => exact .inr (.inl h.symm)

theorem Outcome.UnlessStuck.bind {o o' : Outcome σ α} {f f' : α → σ → Outcome σ β} (h : o.UnlessStuck o')
    (hf : ∀ a s, (f a s).UnlessStuck (f' a s)) : (o.bind f).UnlessStuck (o'.bind f') := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | done a s => cases (show o' = _ from h); exact hf a s
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.handle {o o' : Outcome σ α} {h h' : Value → σ → Outcome σ α}
    (ho : o.UnlessStuck o') (hh : ∀ e s, (h e s).UnlessStuck (h' e s)) :
    (o.handle h).UnlessStuck (o'.handle h') := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := ho
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact ho.elim
  | stuck => trivial
  | raised e s => cases (show o' = _ from ho); exact hh e s
  | _ => cases (show o' = _ from ho); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.turn {o o' : Outcome σ Value} (h : o.UnlessStuck o') :
    o.turn.UnlessStuck o'.turn := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.unbind (M : Memory σ) {o o' : Outcome σ α} (h : o.UnlessStuck o') :
    (o.unbind M).UnlessStuck (o'.unbind M) := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.leaveCall (M : Memory σ) (bound : List (Name × Passed)) (s : σ)
    {o o' : Outcome σ Value} (h : o.UnlessStuck o') :
    (o.leaveCall M bound s).UnlessStuck (o'.leaveCall M bound s) := by
  induction o generalizing o' with
  | performed op v s' k ih =>
    cases o' with
    | performed op' v' s'' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      unfold Outcome.leaveCall
      split
      · exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
      · exact Outcome.UnlessStuck.refl _
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.lift (M : Memory σ) (s : σ) {o o' : Outcome σ α} (h : o.UnlessStuck o') :
    (o.lift M s).UnlessStuck (o'.lift M s) := by
  induction o generalizing o' with
  | performed op v s₁ k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.answer {o o' : Outcome σ Value} {f f' : Answer → σ → Outcome σ β}
    (h : o.UnlessStuck o') (hf : ∀ a s, (f a s).UnlessStuck (f' a s)) :
    (o.answer f).UnlessStuck (o'.answer f') := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | done a s => cases (show o' = _ from h); exact hf (.value a) s
  | raised e s => cases (show o' = _ from h); exact hf (.error e) s
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.runBody (M : Memory σ) {resume resume' : Answer → World → Outcome σ Value}
    (hr : ∀ u x, (resume u x).UnlessStuck (resume' u x)) {o o' : Outcome σ Value} {resumed : Bool}
    (h : o.UnlessStuck o') :
    (o.runBody M resume resumed).UnlessStuck (o'.runBody M resume' resumed) := by
  induction o generalizing o' resumed with
  | performed op u s k ih =>
    cases o' with
    | performed op' u' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      unfold Outcome.runBody
      split
      · exact (hr (.value u) _).bind fun r s₃ => Outcome.UnlessStuck.lift M s₃ (ih (.value r) _ (hk _ _))
      · exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | raised e s =>
    cases (show o' = _ from h)
    unfold Outcome.runBody
    split
    · exact Outcome.UnlessStuck.refl _
    · exact hr _ _
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem Outcome.UnlessStuck.handleWith (M : Memory σ) (effect : Name) (control : Bool) (hv : Value)
    {call call' : Value → Value → σ → Outcome σ Value}
    (hcall : ∀ c v s, (call c v s).UnlessStuck (call' c v s)) {o o' : Outcome σ Value}
    (h : o.UnlessStuck o') :
    (o.handleWith M effect control hv call).UnlessStuck (o'.handleWith M effect control hv call') := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      unfold Outcome.handleWith
      split
      · cases hv.clause? op.name with
        | none => exact Outcome.UnlessStuck.refl _
        | some c =>
          dsimp only
          split
          · exact Outcome.UnlessStuck.runBody M (fun u x => ih u x (hk u x)) (hcall c v s)
          · exact (hcall c v s).answer fun w _ => ih w _ (hk w _)
      · exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

/-- Each outcome of `m` is the outcome of `m'` from the same state, or is stuck. -/
def Eval.UnlessStuck (m m' : Eval σ α) : Prop := ∀ s, (m s).UnlessStuck (m' s)

namespace Eval.UnlessStuck

theorem refl (m : Eval σ α) : m.UnlessStuck m := fun _ => Outcome.UnlessStuck.refl _

theorem fail (m : Eval σ α) : (Eval.fail .stuck : Eval σ α).UnlessStuck m := fun _ => trivial

theorem bind {m m' : Eval σ α} {f f' : α → Eval σ β} (hm : m.UnlessStuck m')
    (hf : ∀ a, (f a).UnlessStuck (f' a)) : (m >>= f).UnlessStuck (m' >>= f') := fun s =>
  (hm s).bind fun a => hf a

theorem ite (b : Bool) {m₁ m₁' m₂ m₂' : Eval σ α} (h₁ : m₁.UnlessStuck m₁')
    (h₂ : m₂.UnlessStuck m₂') : (if b then m₁ else m₂).UnlessStuck (if b then m₁' else m₂') := by
  cases b
  · exact h₂
  · exact h₁

theorem withVar (M : Memory σ) (x : Name) (v : Value) {m m' : Eval σ α}
    (hm : m.UnlessStuck m') : (Eval.withVar M x v m).UnlessStuck (Eval.withVar M x v m') := fun s =>
  (hm (M.bind s x v)).unbind M

theorem _root_.Stilt.Outcome.UnlessStuck.release (M : Memory σ) (cells : List (Name × Ty × Nat))
    {o o' : Outcome σ α} (h : o.UnlessStuck o') : (o.release M cells).UnlessStuck (o'.release M cells) := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      simp only [Outcome.release, Outcome.after]
      split
      · exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
      · exact Outcome.UnlessStuck.refl _
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem _root_.Stilt.Outcome.UnlessStuck.letGo (M : Memory σ) (before : World) {o o' : Outcome σ α}
    (h : o.UnlessStuck o') : (o.letGo M before).UnlessStuck (o'.letGo M before) := by
  induction o generalizing o' with
  | performed op v s k ih =>
    cases o' with
    | performed op' v' s' k' =>
      obtain ⟨rfl, rfl, rfl, hk⟩ := h
      exact ⟨rfl, rfl, rfl, fun w x => ih w x (hk w x)⟩
    | _ => exact h.elim
  | stuck => trivial
  | _ => cases (show o' = _ from h); exact Outcome.UnlessStuck.refl _

theorem withInit (M : Memory σ) (x : Name) (init : Expr) (v : Value) {m m' : Eval σ α}
    (hm : m.UnlessStuck m') : (Eval.withInit M x init v m).UnlessStuck (Eval.withInit M x init v m') :=
  fun s => (hm (M.bindInit s x init v)).unbind M

theorem withVars (M : Memory σ) {m m' : Eval σ α} (hm : m.UnlessStuck m') :
    ∀ bindings, (Eval.withVars M bindings m).UnlessStuck (Eval.withVars M bindings m')
  | [] => hm
  | (x, v) :: bindings => withVar M x v (withVars M hm bindings)

theorem handle {m m' : Eval σ α} {h h' : Value → Eval σ α} (hm : m.UnlessStuck m')
    (hh : ∀ e, (h e).UnlessStuck (h' e)) : (Eval.handle m h).UnlessStuck (Eval.handle m' h') := fun s =>
  (hm s).handle fun e => hh e

theorem turn {m m' : Eval σ Value} (hm : m.UnlessStuck m') : (Eval.turn m).UnlessStuck (Eval.turn m') :=
  fun s => (hm s).turn

theorem forEach {body body' : Value → Eval σ Bool} (h : ∀ v, (body v).UnlessStuck (body' v)) :
    ∀ vs, (Eval.forEach body vs).UnlessStuck (Eval.forEach body' vs)
  | [] => refl _
  | v :: vs => bind (h v) fun b => ite b (forEach h vs) (refl _)

theorem invoke (M : Memory σ) (captured : List (Name × Value)) (params : List Param)
    (args : List Passed) {body body' : Eval σ Value} (h : body.UnlessStuck body') :
    (Eval.invoke M captured params args body).UnlessStuck (Eval.invoke M captured params args body') := by
  intro s
  unfold Eval.invoke
  split
  · exact Outcome.UnlessStuck.refl _
  · split
    · exact Outcome.UnlessStuck.refl _
    · rename_i callee _
      exact (h callee).leaveCall M _ s

/-- The combinators below take the evaluation of a subexpression as `run`;
each is monotone in it. -/
abbrev Runs (run run' : Expr → Eval σ Value) : Prop := ∀ e, (run e).UnlessStuck (run' e)

theorem list {run run' : Expr → Eval σ Value} (h : Runs run run') :
    ∀ es, (Eval.list run es).UnlessStuck (Eval.list run' es)
  | [] => refl _
  | e :: es => bind (h e) fun _ => bind (list h es) fun _ => refl _

theorem fields {run run' : Expr → Eval σ Value} (h : Runs run run') :
    ∀ fs, (Eval.fields run fs).UnlessStuck (Eval.fields run' fs)
  | [] => refl _
  | (_, e) :: fs => bind (h e) fun _ => bind (fields h fs) fun _ => refl _

theorem path {run run' : Expr → Eval σ Value} (h : Runs run run') :
    ∀ ps, (Eval.path run ps).UnlessStuck (Eval.path run' ps)
  | [] => refl _
  | .field _ :: ps => bind (path h ps) fun _ => refl _
  | .index i :: ps =>
    bind (bind (h i) fun _ => refl _) fun _ => bind (path h ps) fun _ => refl _

theorem args {run run' : Expr → Eval σ Value} (h : Runs run run') :
    ∀ as, (Eval.args run as).UnlessStuck (Eval.args run' as)
  | [] => refl _
  | .value e :: as => bind (h e) fun _ => bind (args h as) fun _ => refl _
  | .inout ⟨_, ps⟩ :: as => bind (path h ps) fun _ => bind (args h as) fun _ => refl _

theorem guarded (M : Memory σ) {run run' : Expr → Eval σ Value} (h : Runs run run')
    (bs : List Name) (g body : Expr) {next next' : Eval σ Value} (hn : next.UnlessStuck next') :
    ∀ ways, (Eval.guarded M run bs g body next ways).UnlessStuck
      (Eval.guarded M run' bs g body next' ways)
  | [] => hn
  | us :: ways => by
    simp only [Eval.guarded]
    split
    · exact bind (withVars M (bind (h g) fun _ => refl _) _) fun b =>
        ite b (withVars M (h body) _) (guarded M h bs g body hn ways)
    · exact refl _

theorem select (M : Memory σ) {run run' : Expr → Eval σ Value} (h : Runs run run') :
    ∀ (arms : List Arm) (v : Value),
      (Eval.select M run arms v).UnlessStuck (Eval.select M run' arms v)
  | [], _ => refl _
  | arm :: arms, v => by
    simp only [Eval.select]
    split
    · split
      · split
        · exact withVars M (h _) _
        · exact refl _
      · exact select M h arms v
    · exact guarded M h _ _ _ (select M h arms v) _

theorem assign (M : Memory σ) {run run' : Expr → Eval σ Value} (h : Runs run run') (x : Name)
    (ps : List Projection) (value : Expr) :
    (Eval.assign M run x ps value).UnlessStuck (Eval.assign M run' x ps value) :=
  bind (path h ps) fun _ => bind (h value) fun _ => bind (refl _) fun _ => refl _

theorem loop (M : Memory σ) {run run' : Expr → Eval σ Value} (h : Runs run run') (x : Name)
    (e body : Expr) : (Eval.loop M run x e body).UnlessStuck (Eval.loop M run' x e body) :=
  bind (bind (h e) fun _ => refl _) fun vs =>
    bind (forEach (fun v => withVar M x v (turn (h body))) vs) fun _ => refl _

end Eval.UnlessStuck

end Stilt
