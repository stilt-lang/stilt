import Stilt.Staging.Blind
import Stilt.Selection

/-!
# Blind code ends the same way in every world

`Same m` says that a step, from each frame, ends the same way in every world: with the same
value, raise, jump or panic, the same frame, and the world it started in. The steps of the
evaluator keep it, so running blind code has it (`blind_eval`).
-/

namespace Stilt.Staging

/-- How a step ends when the world has no part in it. -/
inductive Ends (α : Type) where
  | done (a : α) (fr : Copy.Frame)
  | raised (e : Value) (fr : Copy.Frame)
  | jumped (j : Jump) (fr : Copy.Frame)
  | panicked (k : PanicKind) (fr : Copy.Frame)
  | outOfFuel
  | stuck

/-- The outcome in a world. -/
def Ends.at {α : Type} (x : World) : Ends α → Outcome Copy.State α
  | .done a fr => .done a (fr, x)
  | .raised e fr => .raised e (fr, x)
  | .jumped j fr => .jumped j (fr, x)
  | .panicked k fr => .panicked k (fr, x)
  | .outOfFuel => .outOfFuel
  | .stuck => .stuck

/-- From each frame, `m` ends the same way in every world. -/
def Same {α : Type} (m : Eval Copy.State α) : Prop :=
  ∀ fr, ∃ r : Ends α, ∀ x, m (fr, x) = r.at x

namespace Same

variable {α β : Type} {wb : WriteBack}

theorem fault (f : Fault) (fr : Copy.Frame) :
    ∃ r : Ends α, ∀ x, (Outcome.fault f (fr, x) : Outcome Copy.State α) = r.at x := by
  cases f with
  | panic k => exact ⟨.panicked k fr, fun _ => rfl⟩
  | stuck => exact ⟨.stuck, fun _ => rfl⟩

theorem pure (a : α) : Same (Pure.pure a : Eval Copy.State α) := fun fr => ⟨.done a fr, fun _ => rfl⟩

theorem outOfFuel : Same (Eval.outOfFuel : Eval Copy.State α) := fun _ => ⟨.outOfFuel, fun _ => rfl⟩

theorem fail (f : Fault) : Same (Eval.fail f : Eval Copy.State α) := fun fr => fault f fr

theorem throw (e : Value) : Same (Eval.throw e : Eval Copy.State α) := fun fr =>
  ⟨.raised e fr, fun _ => rfl⟩

theorem jump (j : Jump) : Same (Eval.jump j : Eval Copy.State α) := fun fr =>
  ⟨.jumped j fr, fun _ => rfl⟩

theorem ofExcept (x : Except Fault α) : Same (Eval.ofExcept x : Eval Copy.State α) := by
  cases x with
  | ok a => exact pure a
  | error f => exact fail f

theorem inspect {f : Copy.State → Except Fault α} (hf : ∀ fr x y, f (fr, x) = f (fr, y)) :
    Same (Eval.inspect f) := fun fr => by
  obtain ⟨r, hr⟩ := ofExcept (f (fr, World.start "")) fr
  exact ⟨r, fun x => by rw [← hr x]; simp only [Eval.inspect]; rw [hf fr x (World.start "")]⟩

theorem bind {m : Eval Copy.State α} {f : α → Eval Copy.State β} (hm : Same m)
    (hf : ∀ a, Same (f a)) : Same (m >>= f) := fun fr => by
  obtain ⟨r, hr⟩ := hm fr
  have h : ∀ x, (m >>= f) (fr, x) = (r.at x).bind f := fun x => by rw [← hr x]; rfl
  cases r with
  | done a fr' =>
    obtain ⟨r', hr'⟩ := hf a fr'
    exact ⟨r', fun x => by rw [h, ← hr' x]; rfl⟩
  | raised e fr' => exact ⟨.raised e fr', fun x => h x⟩
  | jumped j fr' => exact ⟨.jumped j fr', fun x => h x⟩
  | panicked k fr' => exact ⟨.panicked k fr', fun x => h x⟩
  | outOfFuel => exact ⟨.outOfFuel, fun x => h x⟩
  | stuck => exact ⟨.stuck, fun x => h x⟩

theorem ite (b : Bool) {m₁ m₂ : Eval Copy.State α} (h₁ : Same m₁) (h₂ : Same m₂) :
    Same (if b then m₁ else m₂) := by
  cases b
  · exact h₂
  · exact h₁

theorem handle {m : Eval Copy.State α} {h : Value → Eval Copy.State α} (hm : Same m)
    (hh : ∀ e, Same (h e)) : Same (Eval.handle m h) := fun fr => by
  obtain ⟨r, hr⟩ := hm fr
  have he : ∀ x, Eval.handle m h (fr, x) = (r.at x).handle h := fun x => by rw [← hr x]; rfl
  cases r with
  | raised e fr' =>
    obtain ⟨r', hr'⟩ := hh e fr'
    exact ⟨r', fun x => by rw [he, ← hr' x]; rfl⟩
  | done a fr' => exact ⟨.done a fr', fun x => he x⟩
  | jumped j fr' => exact ⟨.jumped j fr', fun x => he x⟩
  | panicked k fr' => exact ⟨.panicked k fr', fun x => he x⟩
  | outOfFuel => exact ⟨.outOfFuel, fun x => he x⟩
  | stuck => exact ⟨.stuck, fun x => he x⟩

theorem turn {m : Eval Copy.State Value} (hm : Same m) : Same (Eval.turn m) := fun fr => by
  obtain ⟨r, hr⟩ := hm fr
  have he : ∀ x, Eval.turn m (fr, x) = (r.at x).turn := fun x => by rw [← hr x]; rfl
  cases r with
  | done a fr' => exact ⟨.done true fr', fun x => he x⟩
  | jumped j fr' =>
    cases j with
    | brk => exact ⟨.done false fr', fun x => he x⟩
    | cont => exact ⟨.done true fr', fun x => he x⟩
    | ret v => exact ⟨.jumped (.ret v) fr', fun x => he x⟩
  | raised e fr' => exact ⟨.raised e fr', fun x => he x⟩
  | panicked k fr' => exact ⟨.panicked k fr', fun x => he x⟩
  | outOfFuel => exact ⟨.outOfFuel, fun x => he x⟩
  | stuck => exact ⟨.stuck, fun x => he x⟩

theorem withVar (y : Name) (v : Value) {m : Eval Copy.State α} (hm : Same m) :
    Same (Eval.withVar (Copy.memoryWith wb) y v m) := fun fr => by
  obtain ⟨r, hr⟩ := hm ((y, v) :: fr)
  have he : ∀ x, Eval.withVar (Copy.memoryWith wb) y v m (fr, x) =
      (r.at x).unbind (Copy.memoryWith wb) := fun x => by rw [← hr x]; rfl
  cases r with
  | done a fr' => exact ⟨.done a fr'.tail, fun x => he x⟩
  | raised e fr' => exact ⟨.raised e fr'.tail, fun x => he x⟩
  | jumped j fr' => exact ⟨.jumped j fr'.tail, fun x => he x⟩
  | panicked k fr' => exact ⟨.panicked k fr'.tail, fun x => he x⟩
  | outOfFuel => exact ⟨.outOfFuel, fun x => he x⟩
  | stuck => exact ⟨.stuck, fun x => he x⟩

theorem withInit_eq (y : Name) (init : Expr) (v : Value) (m : Eval Copy.State α) :
    Eval.withInit (Copy.memoryWith wb) y init v m = Eval.withVar (Copy.memoryWith wb) y v m := by
  funext s
  unfold Eval.withInit Eval.withVar Memory.bindInit
  cases init <;> rfl

theorem withInit (y : Name) (init : Expr) (v : Value) {m : Eval Copy.State α} (hm : Same m) :
    Same (Eval.withInit (Copy.memoryWith wb) y init v m) := by
  rw [withInit_eq]; exact withVar y v hm

theorem withVars {m : Eval Copy.State α} (hm : Same m) : ∀ bs : List (Name × Value),
    Same (Eval.withVars (Copy.memoryWith wb) bs m)
  | [] => hm
  | (y, v) :: bs => withVar y v (withVars hm bs)

theorem asInt (v : Value) : Same (Eval.asInt v : Eval Copy.State Int) := by
  cases v <;> first | exact pure _ | exact fail _

theorem asBool (v : Value) : Same (Eval.asBool v : Eval Copy.State Bool) := by
  cases v <;> first | exact pure _ | exact fail _

theorem asList (v : Value) : Same (Eval.asList v : Eval Copy.State (List Value)) := by
  cases v <;> first | exact pure _ | exact fail _

theorem forEach {body : Value → Eval Copy.State Bool} (hb : ∀ v, Same (body v)) :
    ∀ vs, Same (Eval.forEach body vs)
  | [] => pure ()
  | v :: vs => bind (hb v) fun b => ite b (forEach hb vs) (pure ())

theorem declare (D : Decls) (R : Name) (written : List (Name × Value)) :
    Same (Eval.declare D R written : Eval Copy.State Value) := by
  unfold Eval.declare
  split
  · split
    · exact pure _
    · exact fail _
  · exact fail _

theorem method (D : Decls) (t m : Name) (τ : Ty) :
    Same (Eval.method D t m τ : Eval Copy.State Value) := by
  unfold Eval.method
  split
  · split
    · exact pure _
    · exact fail _
  · exact fail _

/-- A call's end, given how its body ends. -/
theorem leaveCall (bound : List (Name × Passed)) (fr : Copy.Frame) (r : Ends Value) :
    ∃ r' : Ends Value, ∀ x, (r.at x).leaveCall (Copy.memoryWith wb) bound (fr, x) = r'.at x := by
  -- Leaving writes the frame alone.
  have hleave : ∀ (fr' : Copy.Frame) (x : World), (Copy.memoryWith wb).leave (fr, x) (fr', x) bound =
      (·, x) <$> Copy.leave fr fr' (wb.order bound) := fun _ _ => rfl
  have hset : ∀ (fr' : Copy.Frame) (x : World),
      (Copy.memoryWith wb).setWorld (fr, x) ((Copy.memoryWith wb).world (fr', x)) = (fr, x) :=
    fun _ _ => rfl
  cases r with
  | done v fr' =>
    simp only [Ends.at, Outcome.leaveCall, hleave, hset]
    cases Copy.leave fr fr' (wb.order bound) with
    | ok fr'' => exact ⟨.done v fr'', fun _ => rfl⟩
    | error f => exact fault f fr
  | raised v fr' =>
    simp only [Ends.at, Outcome.leaveCall, hleave, hset]
    cases Copy.leave fr fr' (wb.order bound) with
    | ok fr'' => exact ⟨.raised v fr'', fun _ => rfl⟩
    | error f => exact fault f fr
  | jumped j fr' =>
    cases j with
    | brk => exact ⟨.stuck, fun _ => rfl⟩
    | cont => exact ⟨.stuck, fun _ => rfl⟩
    | ret v =>
      simp only [Ends.at, Outcome.leaveCall, hleave, hset]
      cases Copy.leave fr fr' (wb.order bound) with
      | ok fr'' => exact ⟨.done v fr'', fun _ => rfl⟩
      | error f => exact fault f fr
  | panicked k fr' =>
    simp only [Ends.at, Outcome.leaveCall, hleave, hset]
    cases Copy.leave fr fr' (wb.order bound) with
    | ok fr'' => exact ⟨.panicked k fr'', fun _ => rfl⟩
    | error f => exact fault f fr
  | outOfFuel => exact ⟨.outOfFuel, fun _ => rfl⟩
  | stuck => exact ⟨.stuck, fun _ => rfl⟩

theorem invoke (captured : List (Name × Value)) (params : List Param) (passed : List Passed)
    {body : Eval Copy.State Value} (hb : Same body) :
    Same (Eval.invoke (Copy.memoryWith wb) captured params passed body) := fun fr => by
  unfold Eval.invoke
  cases bindArgs params passed with
  | none => exact ⟨.stuck, fun _ => rfl⟩
  | some bound =>
    have henter : ∀ x : World, (Copy.memoryWith wb).enter (fr, x) captured bound =
        (·, x) <$> Copy.enter fr captured bound := fun _ => rfl
    simp only [henter]
    cases Copy.enter fr captured bound with
    | error f => exact fault f fr
    | ok callee =>
      obtain ⟨r, hr⟩ := hb callee
      obtain ⟨r', hr'⟩ := leaveCall (wb := wb) bound fr r
      exact ⟨r', fun x => by rw [← hr' x, ← hr x]; rfl⟩

end Same

/-! ## Running blind code -/

variable {D : Decls} {F : List Name} {wb : WriteBack}

/-- Running blind code ends the same way in every world. -/
def BlindRun (D : Decls) (F : List Name) (run : Expr → Eval Copy.State Value) : Prop :=
  ∀ e, isBlind D F e = true → Same (run e)

namespace Same

variable {run : Expr → Eval Copy.State Value} (h : BlindRun D F run)
include h

theorem list : ∀ es, exprsBlind D F es = true → Same (Eval.list run es)
  | [], _ => pure _
  | e :: es, hes => by
    simp only [exprsBlind, Bool.and_eq_true] at hes
    exact bind (h e hes.1) fun _ => bind (list es hes.2) fun _ => pure _

theorem fields : ∀ fs, fieldsBlind D F fs = true → Same (Eval.fields run fs)
  | [], _ => pure _
  | (_, e) :: fs, hfs => by
    simp only [fieldsBlind, Bool.and_eq_true] at hfs
    exact bind (h e hfs.1) fun _ => bind (fields fs hfs.2) fun _ => pure _

theorem path : ∀ ps, pathBlind D F ps = true → Same (Eval.path run ps)
  | [], _ => pure _
  | .field _ :: ps, hps => bind (path ps (by simpa [pathBlind] using hps)) fun _ => pure _
  | .index i :: ps, hps => by
    simp only [pathBlind, Bool.and_eq_true] at hps
    exact bind (bind (h i hps.1) asInt) fun _ => bind (path ps hps.2) fun _ => pure _

theorem args : ∀ as, argsBlind D F as = true → Same (Eval.args run as)
  | [], _ => pure _
  | .value e :: as, has => by
    simp only [argsBlind, Bool.and_eq_true] at has
    exact bind (h e has.1) fun _ => bind (args as has.2) fun _ => pure _
  | .inout ⟨_, ps⟩ :: as, has => by
    simp only [argsBlind, Bool.and_eq_true] at has
    exact bind (path h ps has.1) fun _ => bind (args as has.2) fun _ => pure _

omit h in
theorem armsBlind_mem : ∀ {arms : List Arm} {arm : Arm}, armsBlind D F arms = true → arm ∈ arms →
    isBlind D F arm.body = true ∧ ∀ g, arm.guard = some g → isBlind D F g = true
  | ⟨_, _, _, _⟩ :: _, _, h, hm => by
    simp only [armsBlind, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨h.1.2, fun g hg => by subst hg; exact h.1.1⟩
    · exact armsBlind_mem h.2 hm

theorem select {arms : List Arm} (ha : armsBlind D F arms = true) (v : Value) :
    Same (Eval.select (Copy.memoryWith wb) run arms v) :=
  Eval.select_of Same (.inl (fail _)) (.inl (fail _))
    (fun _ hm _ _ _ _ => withVars (h _ (armsBlind_mem ha hm).1) _)
    fun _ hm g hg _ _ _ _ hn => bind
      (withVars (bind (h g ((armsBlind_mem ha hm).2 g hg)) asBool) _)
      fun b => ite b (withVars (h _ (armsBlind_mem ha hm).1) _) hn

theorem assign (x : Name) {ps : List Projection} {value : Expr} (hps : pathBlind D F ps = true)
    (hv : isBlind D F value = true) :
    Same (Eval.assign (Copy.memoryWith wb) run x ps value) := by
  refine bind (path h ps hps) fun p => bind (h value hv) fun v => bind (fun fr => ?_) fun _ => pure _
  have hw : ∀ y : World, (Copy.memoryWith wb).write (fr, y) x p v =
      (·, y) <$> Copy.write fr x p v := fun _ => rfl
  simp only [Eval.update, hw]
  cases Copy.write fr x p v with
  | ok fr' => exact ⟨.done () fr', fun _ => rfl⟩
  | error f => exact fault f fr

theorem loop (x : Name) {e body : Expr} (he : isBlind D F e = true) (hb : isBlind D F body = true) :
    Same (Eval.loop (Copy.memoryWith wb) run x e body) :=
  bind (bind (h e he) asList) fun vs =>
    bind (forEach (fun v => withVar x v (turn (h body hb))) vs) fun _ => pure _

/-- A call of a function of `F`, instantiated or not. -/
theorem callAs (hF : BlindFns D F) {f : Name} (hf : f ∈ F) (types : List Ty) (rows : List Row)
    (passed : List Passed) :
    Same (Eval.callAs D (Copy.memoryWith wb) run false (.function f types rows) passed) := by
  unfold Eval.callAs
  refine ite _ (fail _) ?_
  unfold Eval.call
  dsimp only
  cases hd : D.fn? f with
  | none => exact fail _
  | some d =>
    have hname : d.name = f := by simpa using List.find?_some hd
    refine invoke _ _ _ (h _ ?_)
    rw [isBlind_substRows, isBlind_substTys]
    exact hF d (List.mem_of_find?_eq_some hd) (hname ▸ hf)

end Same

/-- What a callee that names functions of `F` evaluates to. -/
theorem calleeIn_eval {callee : Expr} (hc : calleeIn D F callee = true) (n : Nat)
    (s : Copy.State) : eval D (Copy.memoryWith wb) n callee s = .outOfFuel ∨
      eval D (Copy.memoryWith wb) n callee s = .stuck ∨
      ∃ f types rows, f ∈ F ∧
        eval D (Copy.memoryWith wb) n callee s = .done (.function f types rows) s := by
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    cases callee <;> first | exact Bool.noConfusion hc | skip
    case fnRef f types rows =>
      exact .inr (.inr ⟨f, types, rows, by simpa [calleeIn] using hc, rfl⟩)
    case method t m τ =>
      right
      show Eval.method D t m τ s = _ ∨ ∃ f types rows, _ ∧ Eval.method D t m τ s = _
      unfold Eval.method
      cases hh : τ.head? with
      | none => exact .inl rfl
      | some hd =>
        dsimp only
        cases hi : D.traitImpl? t hd with
        | none => exact .inl rfl
        | some i =>
          have hp := List.find?_some hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          have := List.all_eq_true.1 hc i (List.mem_of_find?_eq_some hi)
          exact .inr ⟨_, _, _, by simpa [hp.1, hp.2] using this, rfl⟩

open Same in
/-- **Blind code doesn't look at the world** (meta.static-expressions, macros.procedural-bodies):
from one frame it ends the same way whatever the program has read and written, with any fuel, and
writes nothing. So running it while the program is built finds what the run would. -/
theorem blind_eval (hF : BlindFns D F) (wb : WriteBack) :
    ∀ n, BlindRun D F (eval D (Copy.memoryWith wb) n)
  | 0, _, _ => outOfFuel
  | n + 1, e, he => by
    have ih := blind_eval hF wb n
    cases e <;> (try simp only [isBlind, Bool.and_eq_true] at he)
    case var x => exact inspect fun _ _ _ => rfl
    case move x => exact inspect fun _ _ _ => rfl
    case int k => exact pure _
    case bool b => exact pure _
    case unit => exact pure _
    case record R _ fs => exact bind (fields ih fs he) fun _ => declare D R _
    case variant T _ C es => exact bind (list ih es he) fun _ => pure _
    case list τ es => exact bind (list ih es he) fun _ => pure _
    case op o es =>
      refine bind (list ih es he.2) fun vs => ?_
      rw [Eval.world_memoryWith_of_ne wb (fun k hk => by rw [hk] at he; exact Bool.noConfusion he.1) vs]
      exact ofExcept _
    case view es => exact bind (list ih es he) fun _ => ofExcept _
    case field e f => exact bind (ih e he) fun _ => ofExcept _
    case index e i => exact bind (ih e he.1) fun _ => bind (bind (ih i he.2) asInt) fun _ => ofExcept _
    case fnRef f types rows => exact pure _
    case method t m τ => exact method D t m τ
    case closure ps result ρ body => exact bind (inspect fun _ _ _ => rfl) fun _ => pure _
    case call callee as result =>
      intro fr
      have hrest : ∀ f types rows, f ∈ F → Same (do
          let passed ← Eval.args (eval D (Copy.memoryWith wb) n) as
          Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) n) false
            (.function f types rows) passed) := fun f types rows hf =>
        bind (args ih as he.2) fun passed => callAs ih hF hf types rows passed
      -- The callee names a function in every world, and the same one.
      obtain ⟨r, hr⟩ := (show Same (eval D (Copy.memoryWith wb) n callee) by
        cases callee <;> first | exact Bool.noConfusion he.1 | exact ih _ rfl) fr
      have hstep : ∀ x, eval D (Copy.memoryWith wb) (n + 1) (.call callee as result) (fr, x) =
          (r.at x).bind fun f => (do
            let passed ← Eval.args (eval D (Copy.memoryWith wb) n) as
            Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) n) false f passed :
              Eval Copy.State Value) := fun x => by rw [← hr x]; rfl
      rcases calleeIn_eval (wb := wb) he.1 n (fr, World.start "") with h | h | ⟨f, types, rows, hf, h⟩
      · rw [hr] at h
        cases r <;> first | exact ⟨.outOfFuel, fun x => hstep x⟩ | cases h
      · rw [hr] at h
        cases r <;> first | exact ⟨.stuck, fun x => hstep x⟩ | cases h
      · rw [hr] at h
        cases r <;> cases h
        obtain ⟨r', hr'⟩ := hrest f types rows hf fr
        exact ⟨r', fun x => by rw [hstep x, ← hr' x]; rfl⟩
    case letIn x τ init body => exact bind (ih init he.1) fun v => withInit x init v (ih body he.2)
    case varIn x τ init body => exact bind (ih init he.1) fun v => withInit x init v (ih body he.2)
    case assign p value =>
      obtain ⟨x, ps⟩ := p
      simp only [isBlind, Bool.and_eq_true] at he
      exact assign ih x he.1 he.2
    case seq a b => exact bind (ih a he.1) fun _ => ih b he.2
    case «if» c τ a b =>
      exact bind (bind (ih c he.1.1) asBool) fun v => ite v (ih a he.1.2) (ih b he.2)
    case «match» e τ arms => exact bind (ih e he.1) fun v => select ih he.2 v
    case «for» x τ e body => exact loop ih x he.1 he.2
    case raise e => exact bind (ih e he) throw
    case «try» e => exact ih e he
    case form _ e => exact ih e he
    case tryCatch e E x h τ => exact handle (ih e he.1) fun v => withVar x v (ih h he.2)
    case «while» c body =>
      have hl := ih (.while c body) (by simp [isBlind, he.1, he.2])
      exact bind (bind (ih c he.1) asBool) fun v =>
        ite v (bind (turn (ih body he.2)) fun g => ite g hl (pure _)) (pure _)
    case «loop» body =>
      have hl := ih (.loop body) (by simp [isBlind, he])
      exact bind (turn (ih body he)) fun g => ite g hl (pure _)
    case «break» => exact jump _
    case «continue» => exact jump _
    case «return» e => exact bind (ih e he) fun v => jump _
    case perform op e => exact Bool.noConfusion he
    case withH E c h b => exact Bool.noConfusion he
    case held ns hs b => exact Bool.noConfusion he

end Stilt.Staging
