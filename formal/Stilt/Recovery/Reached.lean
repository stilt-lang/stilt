import Stilt.Recovery.Stopping
import Stilt.WellTyped

/-!
# What a program with errors runs as

A program with errors runs with a panic of kind `check-error` in place of each body that has an
error (errors.running, program.bodies-with-errors). `stops_at_an_error` says what such a run does,
against the program once it is corrected. A run that reaches no body with an error is the
corrected program's. A run that reaches one panics there, once it has written what the corrected
program writes before that call.
-/

namespace Stilt.Recovery

variable {τ : Type} {F : Frames τ}

/-- The combinators take the evaluation of a subexpression as `run`, and each follows it. -/
abbrev RunsFollow (F : Frames τ) (run' run : Expr → Eval (τ × World) Value) : Prop :=
  ∀ e, Follows F (run' e) (run e)

namespace Follows

section

variable {run' run : Expr → Eval (τ × World) Value} (h : RunsFollow F run' run)

include h

theorem list : ∀ es, Follows F (Eval.list run' es) (Eval.list run es)
  | [] => pure _
  | e :: es => bind (h e) fun _ => bind (list es) fun _ => pure _

theorem fields : ∀ fs, Follows F (Eval.fields run' fs) (Eval.fields run fs)
  | [] => pure _
  | (_, e) :: fs => bind (h e) fun _ => bind (fields fs) fun _ => pure _

theorem path : ∀ ps, Follows F (Eval.path run' ps) (Eval.path run ps)
  | [] => pure _
  | .field _ :: ps => bind (path ps) fun _ => pure _
  | .index i :: ps =>
    bind (bind (h i) fun _ => asInt _) fun _ => bind (path ps) fun _ => pure _

theorem args : ∀ as, Follows F (Eval.args run' as) (Eval.args run as)
  | [] => pure _
  | .value e :: as => bind (h e) fun _ => bind (args as) fun _ => pure _
  | .inout ⟨_, ps⟩ :: as => bind (path h ps) fun _ => bind (args as) fun _ => pure _

theorem guarded (bs : List Name) (g body : Expr) {next' next : Eval (τ × World) Value}
    (hn : Follows F next' next) : ∀ ways,
    Follows F (Eval.guarded F.withWorld run' bs g body next' ways)
      (Eval.guarded F.withWorld run bs g body next ways)
  | [] => hn
  | us :: ways => by
    simp only [Eval.guarded]
    split
    · exact bind (withVars (bind (h g) fun _ => asBool _) _) fun b =>
        ite b (withVars (h body) _) (guarded bs g body hn ways)
    · exact fail _

theorem select : ∀ (arms : List Arm) (v : Value),
    Follows F (Eval.select F.withWorld run' arms v) (Eval.select F.withWorld run arms v)
  | [], _ => fail _
  | arm :: arms, v => by
    simp only [Eval.select]
    split
    · split
      · split
        · exact withVars (h _) _
        · exact fail _
      · exact select arms v
    · exact guarded h _ _ _ (select arms v) _

theorem assign (x : Name) (ps : List Projection) (value : Expr) :
    Follows F (Eval.assign F.withWorld run' x ps value) (Eval.assign F.withWorld run x ps value) :=
  bind (path h ps) fun _ => bind (h value) fun _ => bind (write _ _ _) fun _ => pure _

theorem loop (x : Name) (e body : Expr) :
    Follows F (Eval.loop F.withWorld run' x e body) (Eval.loop F.withWorld run x e body) :=
  bind (bind (h e) fun _ => asList _) fun vs =>
    bind (forEach (fun v => withVar x v (turn (h body))) vs) fun _ => pure _

theorem held (names : List Name) (handles : List Value) (body : Expr) :
    Follows F (Eval.held F.withWorld (run' body) names handles)
      (Eval.held F.withWorld (run body) names handles) :=
  bind (ofExcept _) fun cells =>
    bind (bind (world fun w v x hx => by
      cases ht : World.take cells w with
      | ok p => obtain ⟨vs, y⟩ := p; rw [ht] at hx; cases hx; exact .take ht
      | error e => rw [ht] at hx; cases hx) fun _ => asList _) fun _ => by
        split
        · exact withVars (release _ (h body)) _
        · exact fail _

end

end Follows

/-! ## Evaluation -/

section

variable {B : Name → Prop} {D D' : Decls}

/-- Every body in `B` is a panic of kind `check-error`. -/
def Broken (B : Name → Prop) (D : Decls) : Prop :=
  ∀ f d, B f → D.fn? f = some d → d.body = checkError

theorem call_stops (h : Elsewhere B D D') (hB : Broken B D')
    {run' run : Expr → Eval (τ × World) Value} (hr : RunsFollow F run' run)
    (hc : ∀ e, Follows F (run' checkError) (run e)) (f : Value) (args : List Passed) :
    Follows F (Eval.call D' F.withWorld run' f args) (Eval.call D F.withWorld run f args) := by
  unfold Eval.call
  split
  · exact .invoke _ _ _ (hr _)
  · rename_i name types rows
    cases hf : D.fn? name with
    | none => rw [h.missing name hf]; exact .fail _
    | some d =>
      obtain ⟨d', hf', hp, ht, hw, _, hb⟩ := h.fns name d hf
      rw [hf']
      dsimp only
      rw [hp, hw, show d'.typeArgs types = d.typeArgs types by simp only [FnDecl.typeArgs, ht]]
      refine .invoke _ _ _ ?_
      by_cases hn : B name
      · rw [hB name d' hn hf']; exact hc _
      · rw [hb hn]; exact hr _
  · exact .fail _

theorem callAs_stops (h : Elsewhere B D D') (hB : Broken B D')
    {run' run : Expr → Eval (τ × World) Value} (hr : RunsFollow F run' run)
    (hc : ∀ e, Follows F (run' checkError) (run e)) (control : Bool) (f : Value)
    (args : List Passed) :
    Follows F (Eval.callAs D' F.withWorld run' control f args)
      (Eval.callAs D F.withWorld run control f args) := by
  unfold Eval.callAs
  rw [takesControl_elsewhere h]
  split
  · exact .fail _
  · exact call_stops h hB hr hc f args

theorem eval_checkError (D : Decls) (n : Nat) (s : τ × World) :
    eval D F.withWorld (n + 1) checkError s = .panicked .checkError s := by
  obtain ⟨fr, w⟩ := s; rfl

/-- Evaluation where each body in `B` is a panic gives the outcome that any other bodies in their
place give, or stops at one of them. -/
theorem eval_stops (h : Elsewhere B D D') (hB : Broken B D') :
    ∀ (n : Nat) (e : Expr), Follows F (eval D' F.withWorld n e) (eval D F.withWorld n e)
  | 0, _ => .same fun _ _ _ => trivial
  | n + 1, e => by
    have ih : RunsFollow F (eval D' F.withWorld n) (eval D F.withWorld n) := eval_stops h hB n
    have hc : ∀ e, Follows F (eval D' F.withWorld n checkError) (eval D F.withWorld n e) := by
      intro e
      cases n with
      | zero => exact ih e
      | succ n =>
        refine ⟨fun s => ?_, (ih e).writes⟩
        rw [eval_checkError]
        exact .inr ⟨.inl rfl, (ih e).writes s.2 s (.refl _)⟩
    open Follows in
    cases e with
    | var x => exact inspect _
    | move x => exact inspect _
    | int k => exact pure _
    | bool b => exact pure _
    | unit => exact pure _
    | record R _ fs =>
      refine bind (fields ih fs) fun _ => ?_
      rw [declare_elsewhere h]
      unfold Eval.declare
      split
      · split
        · exact pure _
        · exact fail _
      · exact fail _
    | variant T _ C es => exact bind (list ih es) fun _ => pure _
    | list τ es => exact bind (list ih es) fun _ => pure _
    | op o es => exact bind (list ih es) fun _ => world fun _ _ _ hx => .op hx
    | view es => exact bind (list ih es) fun _ => ofExcept _
    | field e f => exact bind (ih e) fun _ => ofExcept _
    | index e i =>
      exact bind (ih e) fun _ => bind (bind (ih i) fun _ => asInt _) fun _ => ofExcept _
    | fnRef f types rows => exact pure _
    | method t m τ =>
      simp only [eval]
      rw [method_elsewhere h]
      unfold Eval.method
      split
      · split
        · exact pure _
        · exact fail _
      · exact fail _
    | closure ps r ρ body => exact bind (inspect _) fun _ => pure _
    | call callee as =>
      exact bind (ih callee) fun _ => bind (args ih as) fun _ => callAs_stops h hB ih hc _ _ _
    | letIn x τ init body => exact bind (ih init) fun _ => withInit x init _ (ih body)
    | varIn x τ init body => exact bind (ih init) fun _ => withInit x init _ (ih body)
    | assign p value =>
      obtain ⟨x, ps⟩ := p
      exact assign ih x ps value
    | seq a b => exact bind (ih a) fun _ => ih b
    | «if» c τ a b => exact bind (bind (ih c) fun _ => asBool _) fun v => ite v (ih a) (ih b)
    | «match» e τ arms => exact bind (ih e) fun v => select ih arms v
    | «for» x τ e body => exact loop ih x e body
    | raise e => exact bind (ih e) fun _ => same fun _ _ h => h
    | «try» e => exact ih e
    | form _ e => exact ih e
    | tryCatch e E x hd τ => exact handle (ih e) fun _ => withVar x _ (ih hd)
    | «while» c body =>
      exact bind (bind (ih c) fun _ => asBool _) fun v =>
        ite v (bind (turn (ih body)) fun g => ite g (ih _) (pure _)) (pure _)
    | «loop» body => exact bind (turn (ih body)) fun g => ite g (ih _) (pure _)
    | «break» => exact same fun _ _ h => h
    | «continue» => exact same fun _ _ h => h
    | «return» e => exact bind (ih e) fun _ => same fun _ _ h => h
    | perform op e => exact bind (ih e) fun _ => perform _ _
    | withH E c hd b =>
      refine bind (ih hd) fun hv => ⟨fun s => ?_, fun w s hs => ?_⟩
      · exact (((ih b).stops s).handleWith
          (fun f v => (callAs_stops h hB ih hc c f [.value v]).stops)
          (fun w f v => (callAs_stops h hB ih hc c f [.value v]).writes w)
          ((ih b).writes s.2 s (.refl _))).letGo
      · exact (((ih b).writes w s hs).handleWith
          fun w f v => (callAs_stops h hB ih hc c f [.value v]).writes w).letGo
    | held ns hs body => exact bind (list ih hs) fun _ => held ih _ _ body

end

/-! ## Programs -/

theorem Stops.leaveBody {o' o : Outcome (τ × World) Value} (h : Stops F o' o) :
    Stops F o'.leaveBody o.leaveBody := by
  cases o' with
  | performed => obtain ⟨k', rfl, _⟩ := h; exact .inl rfl
  | panicked k s =>
    rcases h with rfl | ⟨hk, h⟩
    · exact .inl rfl
    · exact .inr ⟨hk, h.leaveBody⟩
  | stuck =>
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr h
  | _ =>
    rcases h with rfl | h
    · exact .refl _
    · exact h.elim

open Classical in
/-- The functions with an error in their body: the checker finds something in it, so it has no type
at the function's signature. -/
noncomputable def faulty (p : Program) (f : Name) : Bool :=
  decide (∃ d, p.decls.fn? f = some d ∧ ¬d.WellTyped p.decls d.scope)

/-- `q` is `p` with other bodies for its functions with an error, as a correction of each gives. -/
structure Corrects (q p : Program) : Prop where
  main : q.main = p.main
  decls : Elsewhere (fun f => faulty p f = true) q.decls p.decls

theorem Elsewhere.trans {B : Name → Prop} {D D' D'' : Decls} (h : Elsewhere B D D')
    (h' : Elsewhere B D' D'') : Elsewhere B D D'' where
  records R := (h'.records R).trans (h.records R)
  impls t k := (h'.impls t k).trans (h.impls t k)
  missing f hf := h'.missing f (h.missing f hf)
  fns f d hf := by
    obtain ⟨d', hf', h1, h2, h3, h4, h5⟩ := h.fns f d hf
    obtain ⟨d'', hf'', k1, k2, k3, k4, k5⟩ := h'.fns f d' hf'
    exact ⟨d'', hf'', k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4,
      fun hn => (k5 hn).trans (h5 hn)⟩

theorem Elsewhere.symm {B : Name → Prop} {D D' : Decls} (h : Elsewhere B D D') :
    Elsewhere B D' D where
  records R := (h.records R).symm
  impls t k := (h.impls t k).symm
  missing f hf := by
    cases hd : D.fn? f with
    | none => rfl
    | some d => obtain ⟨d', hf', _⟩ := h.fns f d hd; rw [hf] at hf'; cases hf'
  fns f d' hf' := by
    cases hd : D.fn? f with
    | none => rw [h.missing f hd] at hf'; cases hf'
    | some d =>
      obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h.fns f d hd
      rw [hf'] at he
      cases he
      exact ⟨d, rfl, h1.symm, h2.symm, h3.symm, h4.symm, fun hn => (h5 hn).symm⟩

theorem elsewhere_replaced (B : Name → Bool) (b : Name → Expr) (D : Decls) :
    Elsewhere (fun f => B f = true) D (replaceBodies B b D) where
  records _ := rfl
  impls t h := impls_replaceBodies B b D t h
  missing f h := by rw [fn?_replaceBodies, h]; rfl
  fns f d h := by
    refine ⟨replaced B b f d, by rw [fn?_replaceBodies, h]; rfl, ?_⟩
    unfold replaced
    cases hB : B f <;> simp

theorem broken_replaceBodies (B : Name → Bool) (D : Decls) :
    Broken (fun f => B f = true) (replaceBodies B (fun _ => checkError) D) := by
  intro f d hf hd
  rw [fn?_replaceBodies] at hd
  obtain ⟨d₀, _, rfl⟩ := Option.map_eq_some_iff.1 hd
  simp [replaced, hf]

/-- The run of a program with errors is the run of another version of its faulty bodies, or stops
at one of them. -/
theorem run_stops {p q : Program} (B : Name → Bool) (hm : q.main = p.main)
    (hd : Elsewhere (fun f => B f = true) q.decls p.decls) (init : τ × World) (n : Nat) :
    Stops F ((withErrors B p).run F.withWorld init n) (q.run F.withWorld init n) := by
  have h := ((eval_stops (F := F) (hd.trans (elsewhere_replaced B (fun _ => checkError) p.decls))
    (broken_replaceBodies B p.decls) n p.main).stops init).leaveBody
  unfold Program.run
  rw [hm]
  exact h

/-- **A run that reaches no body with an error is the corrected program's** (errors.running,
program.bodies-with-errors): it has the same outcome, state and output. -/
theorem runs_as_corrected {p q : Program} (hq : Corrects q p) {init : τ × World} {n m : Nat}
    (h : ReachesNone (faulty p) p F.withWorld init n) (hm : n ≤ m) :
    (withErrors (faulty p) p).run F.withWorld init m = q.run F.withWorld init m := by
  have silent : Silent (fun f => faulty p f = true)
      (replaceBodies (faulty p) (fun _ => endless) p.decls) := silent_replaceBodies _ _
  have h1 : q.run F.withWorld init n =
      (replaceIn (faulty p) (fun _ => endless) p).run F.withWorld init n := by
    refine Outcome.Below.leaveBody (o := eval _ F.withWorld n p.main init) ?_ h
    rw [hq.main]
    refine eval_elsewhere (B := fun f => faulty p f = true) ?_ silent F.withWorld n p.main init
    exact (elsewhere_original (faulty p) _ p.decls).trans hq.decls.symm
  have h2 := runs_elsewhere h (Nat.le_refl n) (fun _ => checkError) (fun _ => endless)
  have h3 : (withErrors (faulty p) p).run F.withWorld init n ≠ .outOfFuel := by
    unfold withErrors; rw [h2]; exact h
  rw [Program.run_mono hm h3, Program.run_mono hm (by rw [h1]; exact h), h1]
  exact h2

/-- **A run that reaches a body with an error ends there** (errors.running,
program.bodies-with-errors). It panics with the kind `check-error`, and the corrected program `q`,
given any more fuel, goes on from what the run has written: its output and its standard error begin
with the run's.

Missing from errors.running: the exit status 2, an error in the body of `main` itself or of a
constant, and the parts that a syntax error breaks.

Missing from program.bodies-with-errors: a body without an error of its own that meets the error
type, since the calculus has none. -/
theorem stops_at_an_error {p q : Program} (hq : Corrects q p) {init : τ × World} {n m : Nat}
    (h : ¬ReachesNone (faulty p) p F.withWorld init n)
    (hr : (withErrors (faulty p) p).run F.withWorld init n ≠ .outOfFuel) (hm : n ≤ m) :
    Halts F (q.run F.withWorld init m) ((withErrors (faulty p) p).run F.withWorld init n) := by
  -- Against bodies that never end, the run is no longer the same: it stopped.
  have hs : Stops F ((withErrors (faulty p) p).run F.withWorld init n) .outOfFuel := by
    have := run_stops (F := F) (p := p) (q := replaceIn (faulty p) (fun _ => endless) p)
      (faulty p) rfl (elsewhere_original (faulty p) _ p.decls) init n
    rwa [Classical.not_not.1 h] at this
  have hq' := run_stops (F := F) (faulty p) hq.main hq.decls init m
  rw [Program.run_mono hm hr] at hq'
  generalize (withErrors (faulty p) p).run F.withWorld init n = r at *
  cases r with
  | panicked k s =>
    rcases hs with hs | ⟨hk, _⟩
    · cases hs
    · rcases hq' with hq' | ⟨_, h⟩
      · rw [hq']; exact ⟨hk, .refl _⟩
      · exact ⟨hk, h⟩
  | stuck =>
    rcases hs with hs | hs
    · cases hs
    · exact hs
  | outOfFuel => exact absurd rfl hr
  | performed => obtain ⟨_, hs, _⟩ := hs; cases hs
  | _ =>
    rcases hs with hs | hs
    · cases hs
    · exact hs.elim

/-- What a run writes begins with what is written at each point that it comes after. -/
theorem AllAfter.output {w : World} {o : Outcome (τ × World) Value} {x : Output} (h : AllAfter w o)
    (hx : o.output = some x) : ∃ t u, x.out = w.out ++ t ∧ x.err = w.err ++ u := by
  cases o <;> simp only [Outcome.output, Option.some.injEq, reduceCtorEq] at hx <;> subst hx
  case performed => exact ⟨_, _, h.1.1.choose_spec, h.1.2.choose_spec⟩
  all_goals exact ⟨_, _, h.1.choose_spec, h.2.choose_spec⟩

end Stilt.Recovery
