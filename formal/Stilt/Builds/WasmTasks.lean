import Stilt.Parallel.Typed
import Stilt.Tasks.Order.Same

/-!
# Tasks and `std.par` on a target with one thread

A `wasm32-wasip1` module has one thread: `task.threads()` runs a task where `spawn` starts it, and
`std.par` runs its closures in order (wasm.tasks-in-order). A native target runs a task beside the
code after its `spawn` (`Eval.aside`), and the closures at the same time (`Eval.inParallel`). A
program that does both, as often as it likes and as what it was given decides, ends the same on
either target (`tasks_in_order`).

Threads also share values, which they reach in blocks of `when`. There a run is the steps of its
threads (`Stilt.Tasks.Order`), and a module always takes the next step of the first thread that
hasn't ended. It shows what any order of the steps shows (`module_shows`), and no `when` ever
waits on it (`module_when`).
-/

namespace Stilt

namespace Builds

variable {D : Decls}

/-- How a target runs what `task.threads()` and `std.par` are given: on threads, or in order on
the one it has. -/
inductive Threads
  | several
  | one

/-- A task's run, with the code after its `spawn`. -/
def Threads.spawn {α : Type} : Threads → Eval Copy.State Value → (Value → Eval Copy.State α) →
    Eval Copy.State α
  | .several => Eval.aside
  | .one => Eval.bind

/-- The run of the calls that a function of `std.par` makes. -/
def Threads.par : Threads → List (Eval Copy.State Value) → Eval Copy.State (List Value)
  | .several => Eval.inParallel
  | .one => Eval.sequentially

/-- What a program gives to threads: a task, or the calls of a function of `std.par`, then what
it does with what they gave; or code that gives nothing to a thread. -/
inductive Plan
  | code (run : Eval Copy.State Value)
  | spawn (f : Value) (rest : Value → Plan)
  | par (calls : List (Value × List Value)) (rest : List Value → Plan)

/-- A call of a function value. -/
def callOf (D : Decls) (n : Nat) (f : Value) (args : List Value) : Eval Copy.State Value :=
  Eval.call D Copy.memory (eval D Copy.memory n) f (args.map .value)

/-- The plan's run on a target. -/
def Plan.run (D : Decls) (n : Nat) (t : Threads) : Plan → Eval Copy.State Value
  | .code run => run
  | .spawn f rest => t.spawn (callOf D n f []) fun v => (rest v).run D n t
  | .par calls rest =>
    Eval.bind (t.par (calls.map fun c => callOf D n c.1 c.2)) fun vs => (rest vs).run D n t

/-- The rules of tasks and of `std.par` hold of each thing that the plan gives to a thread: a
task's function has a task's row (tasks.task-functions), and a closure of `std.par` an empty one
(par.what-runs-in-parallel). -/
inductive Plan.Typed (D : Decls) (Γ : Ctx) (η : REnv) : Plan → Prop
  | code {run : Eval Copy.State Value} : Plan.Typed D Γ η (.code run)
  | spawn {f : Value} {rest : Value → Plan} {result : Ty} {ρ : Row} (row : ρ.OfTask)
      (function : Value.Typed D f ((Ty.fn [] result ρ).close η))
      (then_ : ∀ v, Value.Typed D v (result.close η) → Plan.Typed D Γ η (rest v)) :
      Plan.Typed D Γ η (.spawn f rest)
  | par {calls : List (Value × List Value)} {rest : List Value → Plan}
      (closures : ∀ c ∈ calls, ∃ ps result, Value.Typed D c.1 ((Ty.fn ps result Row.pure).close η) ∧
        Passed.Typed D Γ η (c.2.map .value) ps)
      (then_ : ∀ vs, Plan.Typed D Γ η (rest vs)) : Plan.Typed D Γ η (.par calls rest)

/-- Two steps that agree on each value that the first gives end the same. -/
theorem bind_congr {σ α β : Type} {m : Eval σ α} {f g : α → Eval σ β} {s : σ}
    (hs : (m s).Settled) (h : ∀ v s', m s = .done v s' → f v s' = g v s') :
    Eval.bind m f s = Eval.bind m g s := by
  unfold Eval.bind
  cases hm : m s with
  | done v s' => exact h v s' hm
  | performed op v s' k => rw [hm] at hs; exact hs.elim
  | _ => rfl

/-- Calls of closures with an empty row, one after another: none ends as a performance, and the
values they give leave a typed state. -/
theorem sequentially_ok (hD : D.Typed) (n : Nat) {Γ : Ctx} {η : REnv} :
    ∀ (calls : List (Value × List Value)) {γ : Copy.State}, State.Typed D γ Γ η →
      (∀ c ∈ calls, ∃ ps result, Value.Typed D c.1 ((Ty.fn ps result Row.pure).close η) ∧
        Passed.Typed D Γ η (c.2.map .value) ps) →
      (Eval.sequentially (calls.map fun c => callOf D n c.1 c.2) γ).Settled ∧
        ∀ vs γ', Eval.sequentially (calls.map fun c => callOf D n c.1 c.2) γ = .done vs γ' →
          State.Typed D γ' Γ η
  | [], γ, hγ, _ => ⟨trivial, fun vs γ' h => by cases h; exact hγ⟩
  | c :: calls, γ, hγ, hc => by
    obtain ⟨ps, result, hf, hp⟩ := hc c List.mem_cons_self
    have hset := call_settled hD n (fun _ h => by simp [Row.pure_close] at h) hf hp hγ
    have hok := call_ok (hD.sound n) hD hf hp γ hγ
    have ih := fun {γ' : Copy.State} (h : State.Typed D γ' Γ η) => sequentially_ok hD n calls h
      fun c' hm => hc c' (List.mem_cons_of_mem _ hm)
    show (Eval.bind (callOf D n c.1 c.2) (fun v => Eval.bind (Eval.sequentially _) fun vs =>
      Eval.pure (v :: vs)) γ).Settled ∧ ∀ vs γ', Eval.bind (callOf D n c.1 c.2) (fun v =>
        Eval.bind (Eval.sequentially _) fun vs => Eval.pure (v :: vs)) γ = .done vs γ' → _
    unfold Eval.bind
    change (callOf D n c.1 c.2 γ).Settled at hset
    change (callOf D n c.1 c.2 γ).Ok D Γ η _ _ at hok
    cases hm : callOf D n c.1 c.2 γ with
    | done v γ₁ =>
      rw [hm] at hok
      obtain ⟨h₁, h₂⟩ := ih hok.2
      simp only [Outcome.bind]
      cases hr : Eval.sequentially (calls.map fun c => callOf D n c.1 c.2) γ₁ with
      | done vs γ₂ =>
        refine ⟨trivial, fun vs' γ' h => ?_⟩
        cases h; exact h₂ vs _ hr
      | performed op v s k => rw [hr] at h₁; exact h₁.elim
      | _ => exact ⟨trivial, fun _ _ h => nomatch h⟩
    | performed op v s k => rw [hm] at hset; exact hset.elim
    | _ => exact ⟨trivial, fun _ _ h => nomatch h⟩

/-- **A module's one thread changes nothing that a program does** (wasm.tasks-in-order, by the
promises of tasks.same-output-under-every-handler and par.sequential-meaning): from a typed state,
a program that gives tasks and closures to threads, each of a type that the rules allow, ends on
the target that runs them in order as on one with threads: the same value, raise or panic, the
same output, and the same shared values.

Missing from wasm.tasks-in-order: blocks of `when` in programs of the calculus. `module_shows` has
them, for any code whose steps are given. -/
theorem tasks_in_order (hD : D.Typed) (n : Nat) {Γ : Ctx} {η : REnv} {p : Plan}
    (hp : p.Typed D Γ η) : ∀ {γ : Copy.State}, State.Typed D γ Γ η →
      p.run D n .one γ = p.run D n .several γ := by
  induction hp with
  | code => intro γ _; rfl
  | @spawn f rest result ρ row hf _ ih =>
    intro γ hγ
    have ho := task_aside hD n row hf hγ fun v => (rest v).run D n .several
    refine Eq.trans ?_ ho.symm
    refine bind_congr (call_settled hD n (row.labels η) hf .nil hγ) fun v γ' h => ?_
    have hok := call_ok (hD.sound n) hD hf .nil γ hγ
    rw [show Eval.call D Copy.memory (eval D Copy.memory n) f [] γ = _ from h] at hok
    exact ih v hok.1 hok.2
  | @par calls rest hc _ ih =>
    intro γ hγ
    have ho : Threads.par .several (calls.map fun c => callOf D n c.1 c.2) γ =
        Threads.par .one (calls.map fun c => callOf D n c.1 c.2) γ :=
      parallel_eq_sequential hD n hγ.1 hγ.2 calls hc
    obtain ⟨hset, hty⟩ := sequentially_ok hD n calls hγ hc
    refine (bind_congr hset fun vs γ' h => ih vs (hty vs γ' h)).trans ?_
    show (Threads.par .one _ γ).bind _ = (Threads.par .several _ γ).bind _
    rw [ho]

/-! ## Blocks of `when` -/

section Steps

variable {S C V : Type} {L : Order.Lang S C V}

/-- **A module shows what threads show in any order** (wasm.tasks-in-order, shared.when). When the
run of `main` on one thread ends, after `n` steps, a run whose threads took their steps in the
order `sched` has shown the same once it ends, with the same status, blocks of `when` among the
steps. -/
theorem module_shows (main : S) (w : Order.World C) {n : Nat}
    (h : (L.sequential (V := V) n (Order.begin main w)).ended = true) {sched : List Nat}
    (he : (L.run (V := V) sched (Order.begin main w)).ended = true) :
    (L.sequential (V := V) n (Order.begin main w)).shows =
      (L.run (V := V) sched (Order.begin main w)).shows :=
  ((Order.same main w n h sched).2.1 he).symm

/-- **On one thread, a `when` never waits**: every thread before the one that takes the step has
ended, so none holds a value. -/
theorem module_when {before : List (Order.Thread S V)} (hb : before.all (·.over) = true)
    {t : Order.Thread S V} {s : S} (hc : t.code = .going s) {block : C → C × S}
    (ha : L.act s = .shared block) (w : Order.World C) : (L.step before t w).isSome = true := by
  have : before.all (!L.reaches ·) = true := by
    refine List.all_eq_true.2 fun u hu => ?_
    have := List.all_eq_true.1 hb u hu
    unfold Order.Thread.over at this
    unfold Order.Lang.reaches
    split at this
    · cases this
    · rfl
  simp [Order.Lang.step, hc, ha, this]

end Steps

end Builds

end Stilt
