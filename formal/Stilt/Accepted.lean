import Stilt.InPlace.Agreement
import Stilt.Modes.Agreement
import Stilt.Cycles.Run
import Stilt.Held.Run
import Stilt.Windows.Sim
import Stilt.Windows.Checked
import Stilt.Parallel.Typed
import Stilt.OneShot.Theorem
import Stilt.Locks.Theorem
import Stilt.HeldNames.Unmerge
import Stilt.Limits
import Stilt.Projections.Theorem
import Stilt.Typing.Known
import Stilt.Handling.Unseen
import Stilt.Alloc.Theorem
import Stilt.Quiet.Theorem
import Stilt.Writable
import Stilt.Modes.Demands
import Stilt.Modes.ParDemands
import Stilt.Tasks.Scopes
import Stilt.Tasks.Starts
import Stilt.Tasks.Lazy
import Stilt.Tasks.Unobservable
import Stilt.Anonymous
import Stilt.Arrays.Sizes
import Stilt.Handling.WithPaired
import Stilt.Natives.Theorem
import Stilt.Analysis.Agree.Theorem
import Stilt.Kinds
import Stilt.Unreachable.Arms
import Stilt.ValueParams.Theorem

/-!
# Accepted programs and their soundness

The checks a program passes before it runs, as one predicate on the core
calculus, and the one theorem that says what they promise of its runs.

A program is **accepted** when it is well typed, which takes in mutability
(modes.what-can-be-modified) and the no-escape check (effects.no-escape), obeys
the law of exclusivity (modes.law), the names of one `when` of one type as one binding
(shared.names-that-may-be-one-place), modifies no source of a view while the view
lives (views.change-while-viewed) and keeps every view inside its sources' scopes
(views.escaping), reaches nothing that a writable binding writes while it writes it
(projections.reaching-written-source), resumes a continuation at most once on each path
(handlers.resume-at-most-once), runs no `when` inside a `when` (shared.locks), keeps the
rules of projections (projections.once-on-every-path), puts no `fixed` value in a
`Shared<T>` (modes.demands), gives `std.par` only `calm` and `portable` functions
(par.what-runs-in-parallel), lets no scope escape (tasks.scope-that-escapes), gives
`Lazy.new` no function that locks (polymorphism.lazy-waits-for-nothing), keeps the limits of
capabilities (facts.capabilities), declares each anonymous record type once, with no home
(`Decls.AnonymousRecords`), declares arrays as the records of their elements, each literal of the
array's size (`Decls.Arrays`), and lets no `with` take a performance that belongs to a caller.
`soundness` says what that gives every run, at every fuel and on every input:

* the run of the reference interpreter's model gets stuck nowhere, raises only an error of the
  type its row allows, and ends by a raise after a `resume` only with a handler that takes control
  of an operation that raises (`typeSoundness`, handlers.raise-after-resume);
* no access to a place is ever reached by another that the law forbids, which
  the model states by what such an access would change: copy-in, copy-out,
  where each body works on copies, and in-place mutation, where every `inout`
  argument is the caller's storage, show the same and write the same output
  (`inPlaceAgreement`), and the law holds of the block of a `when` with any names whose
  handles may reach one value written as one, as the export writes it when they do
  (`Program.HeldNames.aliased`, shared.names-that-may-be-one-place);
* views held as the compiler holds them, windows into their sources' storage
  that hold no copy, show what copies show (`shows_windows`, views.what-view-is), and so do
  writable bindings, which write their source's storage at once there and a copy written back
  when their scope ends in copies (projections.what-view-writes);
* the reuse of storage that the modes of bindings allow, at the last uses of
  `local`, `unique` bindings and the captures of `once` closures, shows nothing
  either (`modesAgreement`);
* no cell of a `Shared<U>` whose `U` can't reach itself is on a cycle in the
  world the run ends in (`on_cycle_can_reach_itself`, cycles.can-form-cycle);
* no code but the `when` holding a shared value's cell reads or writes it: a held cell
  stays held in every state an evaluation reaches, and the `when` puts back in it the value
  its name has when its block ends (`eval_keepsHeld`, `release_puts_back`, shared.when);
* a call of a task's function never ends as a performance, so no continuation leaves its
  task (`continuations_stay`, tasks.continuations-stay-in-task);
* a task's function run beside the code after its `spawn`, as `task.threads()` runs it, from
  the frames where it starts, ends as the sequential run does, a panic or a scope's raise in it
  ending the run there (`task_aside`, tasks.same-output-under-every-handler and
  tasks.scope-failure);
* calls of closures with empty rows run at the same time end as they do run one after
  another, with their values in order or as the first that gives none
  (`parallel_eq_sequential`, par.sequential-meaning and par.panics);
* the body of an operation of a handler that takes control performs at most one `resume` on
  each path, so no continuation is resumed twice, and `main` performs none
  (`Program.OneShot.clause`, `Program.OneShot.main`, handlers.resume-at-most-once);
* a `when`'s block, from a frame whose function values are lock-free, takes no other cell,
  E0430 having rejected every site of `locks` in it, so a task never waits on a value while it
  holds one (`Program.Locks.block`, shared.locks and shared.when-order);
* the call of a function given to `Lazy.new`, from a frame whose function values are lock-free,
  takes no cell, E0435 having rejected every site of `locks` in it (`Program.LazyLocks.call`,
  polymorphism.lazy-waits-for-nothing);
* a call of a lazy value's function, of a type with an empty row, from a typed state, runs the
  same from whatever frames it is called from, giving them back, ends as no performance and no
  raise, and keeps the world's output and input, so the code around a `get` sees only its value
  or its panic (`lazy_unobservable`, polymorphism.lazy-unobservable);
* every path through the body of a projection runs one `yield` to its end or a `return`, and
  at most one to a raise or a performance, so the caller's access runs once
  (`Program.Projections.yields`, projections.once-on-every-path);
* a handler's clause runs the same from whatever frames the calls it ends left, and gives them
  back, so it sees no place of those calls (`callAs_unseen`, handlers.when-place-is-seen);
* a call of a function limited by `without panic`, on panic-free arguments, panics only with
  `overflow` or `deadlock`, and only with `deadlock` when `without overflow` limits it too; one
  limited by `without overflow` alone never panics with `overflow`; a
  call of one limited by `without div`, on arguments whose values at its non-escaping
  parameters are function values that halt, halts; and so does a run whose `main` is limited
  (`Program.PanicKeptBy.kept`, `Program.DivLimited.kept`, effects.without-panic,
  effects.without-overflow and facts.without-div);
* a call of a function limited by `without alloc`, on arguments that allocate nothing when
  called, and a run whose `main` is limited, count no allocation: the counting evaluator runs them
  as the reference interpreter does, with the count where it started (`Program.AllocLimited.kept`,
  facts.without-alloc). `without copy` is checked, and its promise left out;
* a call of a function limited by `without` a capability, given function values made of code that
  has none of it, and a run whose `main` is limited, ask the outside nothing through its natives,
  and start no task for `spawn` (`Program.CapLimited.kept` and `Program.CapLimited.startsNone`,
  facts.capabilities);
* a call of a function value whose type's row holds no `io`, on arguments of its parameter
  types, from any typed state, leaves the world's output, standard error and input as they
  were, and so does the rest of each of its performances, from the world it is resumed in; so
  a run whose `main`'s row holds no `io` writes, reads and asks nothing (`call_keeps`,
  `Program.WellTyped.quiet`, facts.io-and-capabilities);
* every native of the calculus panics only with the kinds its paragraph names, the native sort
  gives the elements again, in order of their keys and stably, and `clamp`'s natives keep a NaN
  (`Natives.kept`, std.no-panics-by-default, std.list-sorting and std.clamp-and-sum).
* a release build, which drops the checks of the operations that the analysis of a body's
  integer values proves, runs as the reference interpreter does (`Program.runRelease_eq`,
  facts.what-proofs-change);
* each use of a function with constructor parameters, which runs as an instance, is made of
  types, and finds for each method of its bounds the member of its constructor's one impl, of the
  trait's signature at the constructor (`Kinds.Checked.kept`);
* a value parameter reads as the constant that the use gives it, of its type and in its range, in
  every function value of a run and from every state; every instance that the program reaches is
  made of types, each argument of the kind that its parameter takes; a function's type at a use
  determines its value arguments; types over value parameters that every choice of values makes
  equal are the same; and a constant given as an argument is the value it runs to
  (`Program.ValueParams.kept`, generics.value-parameters-in-body, generics.value-arguments,
  generics.value-parameters-determined, generics.equal-types and generics.constant-arguments);
* an arm of a `match` found never to match never runs, an `if let` covers every value, and one
  whose pattern is found to cover its type never runs its `else` (`Decls.ArmsKept`);
* two anonymous record types of the same fields are one, their values hold their fields in
  alphabetical order, and a literal of an array gives as many elements as its type's size
  (`Decls.AnonymousKept`, `Program.ArraysKept`).

`Program.check` derives `Program.Accepted` for an exported program, or says why it doesn't.
-/

namespace Stilt

/-- The checks of a program, each a rule of the Reference that the checker
applies before the program runs. -/
structure Program.Accepted (p : Program) : Prop where
  /-- Typing, with mutability and the no-escape check. -/
  wellTyped : p.WellTyped
  /-- The law of exclusivity (modes.law, E0402 and E0404). -/
  exclusive : p.Exclusive
  /-- The law of exclusivity with the names of one `when` whose values have the same type
  as one binding (shared.names-that-may-be-one-place, E0402 and E0404). -/
  heldNames : p.HeldNames
  /-- No source of a view modified while the view lives (views.change-while-viewed, E0423). -/
  viewsRead : p.ViewsRead
  /-- No view outlives its sources' scopes (views.escaping, E0422). -/
  viewsContained : p.ViewsContained
  /-- No body may resume twice on a path: no `resume` in a loop, in a closure literal, after
  another in sequence, or in a branch after one that resumed (handlers.resume-at-most-once,
  E0514), and none outside an operation's body. -/
  oneShot : p.OneShot
  /-- No `when` whose block holds a site of `locks`: a `when`, or a use of a function that has
  the inferred fact, called or as a value, a closure literal's body included (shared.locks,
  E0430). -/
  locks : p.Locks
  /-- Each function and `main` limited by `without panic` keeps the limit (E0204). -/
  panicLimits : p.PanicLimited
  /-- Each function and `main` limited by `without panic, overflow` keeps both (E0204). -/
  overflowLimits : p.OverflowLimited
  /-- Each function and `main` limited by `without overflow` keeps the limit (E0204). -/
  overflowAloneLimits : p.OverflowAloneLimited
  /-- Each function and `main` limited by `without div` keeps the limit (E0204). -/
  divLimits : p.DivLimited
  /-- The rules of projections: every path through a projection's body runs one `yield` to its
  end or a `return` and at most one to a raise or a panic (projections.once-on-every-path,
  E0424); a `yield` only in a projection's body (projections.yield, E0425); a projection's body
  raises nothing of its own (projections.cannot-raise, E0427); and a projection named only as
  the callee of a call where a place is (projections.not-a-value, E0426). -/
  projections : p.Projections
  /-- Each function and `main` limited by `without alloc` keeps the limit (E0204). -/
  allocLimits : p.AllocLimited
  /-- Each function and `main` limited by `without copy` keeps the limit (E0204). No promise rests
  on it: the values of the calculus share no storage, so no step of a run is a copy of what is
  shared. -/
  copyLimits : p.CopyLimited
  /-- Each function and `main` limited by `without` a capability keeps the limit: its body holds
  no native of the capability, no function that has it and no closure literal whose body does
  (facts.capabilities, E0204). -/
  capLimits : p.CapLimited
  /-- The rules of writable bindings: while one writes a source, nothing else reaches it
  (projections.reaching-written-source, E0429), and a view given to a `var` writes every source
  it has (projections.writable-bindings, E0428). No promise below rests on it: a writable binding
  is a call that takes its source `inout`, and the closure that is its scope reaches every other
  variable by copy, so its runs agree in every model whatever the scope reaches. It is the check
  under which that copy is the compiler's reach-through: a scope that reaches no source reads, by
  copy, what the compiler reads in place. -/
  viewsWrite : p.ViewsWrite
  /-- The demands the calculus writes: no value that `Shared.new` takes is `fixed`, by its type
  or, for a closure literal or a binding of one, by what it captures (modes.demands and
  shared.tasks-and-modes, E0432). No promise rests on it: the calculus runs one task at a time, so
  no value is read by one task while another writes it. -/
  demands : p.Demands
  /-- The demands of `std.par`: every function given to `par.map`, `par.each`, `par.both` or
  `par.fold` is `portable` and `calm`, by its type or, for a closure literal or a binding of one,
  by what it captures (par.what-runs-in-parallel, E0431). No promise rests on it: that the calls
  end as one after another rests on their rows, and on the world passing from each to the next
  (`Program.Promises.parallel`). -/
  parDemands : p.ParDemands
  /-- Each form is what the written body's own types make it: a field read through an `Option`
  adds a level only at a field whose type is no `Option` (types.option-field-known). No promise
  rests on it: it says which of two well-typed bodies the source means. -/
  formsKnown : p.FormsKnown
  /-- No scope escapes: a binding of a scope's type is used only as the receiver of `spawn` or
  given to a parameter of a scope's type (tasks.scope-that-escapes, E0434). No promise rests on
  it: a scope holds nothing that a run reads. -/
  scopes : p.ScopesKept
  /-- No function given to `Lazy.new` holds a site of `locks`
  (polymorphism.lazy-waits-for-nothing, E0435). -/
  lazyLocks : p.LazyLocks
  /-- Anonymous record types are records named by their own text, of one field or more in the
  alphabetical order of their names, one declaration for one set of fields, with no home module
  (`Decls.AnonymousRecords`). -/
  anonymous : p.decls.AnonymousRecords
  /-- An array type is the record of its elements' list, with no home (`Decls.Arrays`). -/
  arrays : p.decls.Arrays
  /-- A list literal that makes an array has as many elements as its size (E0311,
  `Program.ArrayLiterals`). -/
  arrayLiterals : p.ArrayLiterals
  /-- No call in a `with`'s block passes the handler a performance through a row variable of the
  enclosing function that its signature doesn't pair with the handler's effect
  (handlers.with-pairing, E0516). No promise rests on it: which performances belong to a caller is
  read off signatures, and a run doesn't keep it. -/
  withPaired : p.WithPaired
  /-- The kinds of the traits over type constructors, their impls and the functions they bound,
  as the program writes them (`Kinds.Checked`, E0337, E0338, E0304, E0311 and E0318). -/
  kinds : p.kinds.Checked
  /-- Value parameters: their types (E0345) and names (E0208, E0348), that a signature determines
  them (E0346), and that each type the program writes is one, with as many arguments as its
  constructor has parameters (E0300), each of the kind that its parameter takes (E0311, E0320 and
  E0347, `Program.ValueParams`). -/
  valueParams : p.ValueParams

/-- What an accepted program's run at a fuel, on an input, keeps of the Reference's promises. -/
structure Program.Promises (p : Program) (fuel : Nat) (input : String) : Prop where
  /-- Finishing with `()`, a raise of the type the row allows, a panic, a raise after a `resume`
  or out of fuel; never stuck (`TypeSoundness`). -/
  typed : (p.runCopy fuel input).Sound p.decls p.row
  /-- No access breaks exclusivity: in place shows and writes what copies do
  (`InPlaceAgreement`). -/
  exclusive : (p.runCopy fuel input).shows = (p.runInPlace fuel input).shows
  /-- shared.names-that-may-be-one-place: the block of every `when`, with any of its names
  written as another of the same type, as the export writes it for handles that reach one
  value, obeys the law of exclusivity, when it binds none of the `when`'s names
  (`Program.HeldNames.aliased`). So the law that `exclusive` rests on holds of the block that
  runs, whichever handles are equal. -/
  heldNames : ∀ w ∈ p.whens, ∀ f : Name → Name, Held.Aliasing w.1 f →
      w.2.bindsNone (fun x => (Held.tyOf w.1 x).isSome) = true → (w.2.rename f).exclusive [] = true
  /-- No view reads a source that changed or is gone: with views as windows into their
  sources' storage, the run shows and writes what copies do (views.what-view-is). A writable
  binding is a call that takes its source `inout` (`Form.writes`): with windows a write through
  it writes the source's storage at once, and in copies its copy, which the end of its scope,
  however it ends, writes back (projections.what-view-writes). -/
  views : (p.runCopy fuel input).shows = (p.runWindows fuel input).shows
  /-- The reuse the modes allow shows nothing and writes nothing else, up to the
  marks in a raised error (`ModesAgreement`). -/
  modes : (p.runCopy fuel input).shows =
    (p.markModes.runMoving fuel input).shows.map Observation.eraseRaised id
  /-- A cell on a cycle, in the world the run ends in, is one of a `Shared<U>` whose `U`
  can reach itself (`on_cycle_can_reach_itself`, cycles.can-form-cycle). -/
  cycles : ∀ w ∈ (p.runCopy fuel input).world, ∀ (u : Ty) (k : Nat), w.Chain (u, k) (u, k) →
    CanReachItself p.decls u
  /-- The discipline of `when`, a property of the evaluator that holds of every evaluation,
  whether the program is accepted or not: no code but the `when` holding a cell reads or
  writes its value. From a state whose world holds a cell, every state an evaluation reaches
  holds it, in every rest of a performance resumed where it is held too, and every cell stays
  in its place (`eval_keepsHeld`); and however a `when`'s block ends, the `when` ends the same
  way with each name's value put back in its cell and the cell let go, every other cell and
  the frames as they were (`release_puts_back`, shared.when). The calculus runs one task at a
  time, so this says nothing of threads. -/
  whenDiscipline : (∀ (n : Nat) (e : Expr) (s : Copy.State) (k : Ty × Nat), s.2.Held k →
      (eval p.decls Copy.memory n e s).KeepsHeld k s.2) ∧
    ∀ (cells : List (Name × Ty × Nat)) (o : Outcome Copy.State Value) (s s' : Copy.State),
      (cells.map Prod.snd).Nodup → o.ending? = some s →
      (∀ x h, (x, h) ∈ cells → ∃ v, Copy.read s.1 x [] = .ok v) →
      (o.release Copy.memory cells).ending? = some s' → Memory.PutBack Copy.frames false cells s s'
  /-- tasks.continuations-stay-in-task: a call of a function value of a task function's type,
  which takes no parameters and whose row holds `io` at most (tasks.task-functions), from any
  typed state, never ends as a performance: no continuation leaves the task
  (`continuations_stay`). -/
  tasks : ∀ (n : Nat) {Γ : Ctx} {η : REnv} {f : Value} {result : Ty} {io : Bool}
      {γ : Copy.State}, Value.Typed p.decls f ((Ty.fn [] result ⟨io, none, [], [], none⟩).close η) →
      State.Typed p.decls γ Γ η →
      (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f [] γ).Settled
  /-- tasks.same-output-under-every-handler and tasks.scope-failure: a task's function, of a type
  whose row is a task's, called with no arguments from any typed state, run beside the code after
  its `spawn` as `task.threads()` runs it, from the frames where it starts, the world in the order
  the sequential run gives, ends as the sequential run does, whatever that code is
  (`task_aside`). The world passes from the task to the code after it, so what this states is that
  neither reads or writes the other's frames. That steps taken in any other order show the same
  output is `Order.same`, of code whose steps are the ones there: that the calculus's
  evaluator is such code isn't proved. -/
  threads : ∀ (n : Nat) {Γ : Ctx} {η : REnv} {f : Value} {result : Ty} {ρ : Row}
      {γ : Copy.State}, ρ.OfTask → Value.Typed p.decls f ((Ty.fn [] result ρ).close η) →
      State.Typed p.decls γ Γ η → ∀ rest : Value → Eval Copy.State Value,
      Eval.aside (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f []) rest γ =
        Eval.bind (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f []) rest γ
  /-- par.sequential-meaning and par.panics: calls of function values whose types have empty
  rows, on arguments of their parameter types, each run from the frame where all start, end as
  they do run one after another, from the first to the last, in every typed world
  (`parallel_eq_sequential`). Each call starts in the world that the one before it left, so this
  says that no call sees another's frame, and models no interleaving of two calls' steps. -/
  parallel : ∀ (n : Nat) {Γ : Ctx} {η : REnv} {γ : Copy.Frame}, Frame.Typed p.decls γ Γ η →
      ∀ {x : World}, World.Typed p.decls x → ∀ calls : List (Value × List Value),
      (∀ c ∈ calls, ∃ ps result, Value.Typed p.decls c.1 ((Ty.fn ps result Row.pure).close η) ∧
        Passed.Typed p.decls Γ η (c.2.map .value) ps) →
      Eval.inParallel (calls.map fun c => Eval.call p.decls Copy.memory
          (eval p.decls Copy.memory n) c.1 (c.2.map .value)) (γ, x) =
        Eval.sequentially (calls.map fun c => Eval.call p.decls Copy.memory
          (eval p.decls Copy.memory n) c.1 (c.2.map .value)) (γ, x)
  /-- handlers.resume-at-most-once: whatever the order of write-back, the body of an operation
  of a handler that takes control, called by a `with` on one-shot values from a one-shot state,
  performs at most one `resume` on each path, so it runs the rest of the block at most once;
  and `main` performs none (`Program.OneShot.clause`, `Program.OneShot.main`). -/
  oneShot : ∀ w : WriteBack,
      (∀ {c v : Value} {s : Copy.State}, c.OneShot → v.OneShot → State.OneShot s →
        (Eval.callAs p.decls (Copy.memoryWith w) (eval p.decls (Copy.memoryWith w) fuel) true c
          [.value v] s).OneShot Value.OneShot 1) ∧
      (eval p.decls (Copy.memoryWith w) fuel p.main ([], {})).OneShot Value.OneShot 0
  /-- shared.locks and shared.when-order: whatever the order of write-back, the block of every
  `when` of the program, as written or instantiated, run from a frame whose function values
  are clear of `locks`, holds no cell in any state it reaches that the world it started in
  didn't, and neither does the rest of a performance, from the world it is resumed in
  (`Program.Locks.block`). So a task inside a `when` takes no other value before it releases
  its own, the premise of `Shared.Deadlock.Step`. A call through a function value made by code
  that locks may still lock (facts.calls-through-function-values). -/
  locks : ∀ (w : WriteBack) (n : Nat), ∀ b ∈ p.whenBlocks, ∀ (ts : TySubst) (rs : RowSubst)
      (s : Copy.State), Frame.Clear .locks p.decls p.decls.locks s.1 →
      (eval p.decls (Copy.memoryWith w) n ((b.substTys ts).substRows rs) s).Clear Site.locksKept
        p.decls p.decls.locks (Value.Clear .locks p.decls p.decls.locks) s.2
  /-- polymorphism.lazy-waits-for-nothing: whatever the order of write-back, the call of every
  function given to `Lazy.new`, as written or instantiated, from a frame whose function values
  are clear of `locks`, holds no cell in any state it reaches that its world didn't, and neither
  does the rest of a performance (`Program.LazyLocks.call`). -/
  lazy : ∀ (w : WriteBack) (n : Nat), ∀ f ∈ p.lazyFns, ∀ (τ : Ty) (ts : TySubst) (rs : RowSubst)
      (s : Copy.State), Frame.Clear .locks p.decls p.decls.locks s.1 →
      (eval p.decls (Copy.memoryWith w) n (((Expr.call f [] τ).substTys ts).substRows rs) s).Clear
        Site.locksKept p.decls p.decls.locks (Value.Clear .locks p.decls p.decls.locks) s.2
  /-- polymorphism.lazy-unobservable: a call of a function value of the type a lazy value's
  function has, which takes nothing and whose row is empty, from any typed state, is one outcome
  from whatever frames it is called from, with them given back, ends as no performance and no
  raise, and keeps the world's output, standard error and input (`lazy_unobservable`). So the
  code around a `get`, which the calculus runs the function at, sees only its value or its panic.
  That two runs give one value is left out. -/
  lazyUnseen : ∀ (n : Nat) {Γ : Ctx} {η : REnv} {f : Value} {τ : Ty} {γ : Copy.State},
      Value.Typed p.decls f ((Ty.fn [] τ Row.pure).close η) → State.Typed p.decls γ Γ η →
      (∃ o : Outcome Copy.State Value, ∀ fr : Copy.Frame,
        Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f [] (fr, γ.2) = o.atFrame fr) ∧
      (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f [] γ).Settled ∧
      (∀ e s, Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f [] γ ≠ .raised e s) ∧
      (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f [] γ).KeepsIo p.decls
        ⟨Row.pure.close η, fun _ => False, performsOf p.decls (Row.pure.close η)⟩ γ.2.io
  /-- projections.once-on-every-path: the body of every projection, run with any fuel from where
  the list its function keeps the access's values in is empty, ends with one value kept, the
  access's, on every path to its end or to a `return`, and with at most one on every path to a
  raise or a performance, whose rest, resumed, again ends so; no path ends with a `break` or a
  `continue` (`Program.Projections.yields`). So the caller's access runs once, and the value the
  function ends with is there. -/
  projections : ∀ rb ∈ p.projectionBodies, ∀ (n : Nat) (s : Copy.State),
      s.1.lookup rb.1 = some (.list []) →
      (eval p.decls Copy.memory n rb.2 s).Yielding rb.1 (s.1.map Prod.fst) (some (some 1))
        (fun _ => True)
  /-- handlers.when-place-is-seen: a handler's clause, called on its operation's argument as a
  `with` calls it, from whatever frames the code it ends left, runs the same and gives them
  back, one outcome for every frame with that frame put back (`callAs_unseen`): the body reaches
  no place of the calls it ends, so whether one is written back before or after the body runs
  can't be observed. A property of the evaluator, whether the program is accepted or not. -/
  unseen : ∀ (n : Nat) (control : Bool) (c v : Value) (w : World), ∃ o : Outcome Copy.State Value,
      ∀ fr : Copy.Frame, Eval.callAs p.decls Copy.memory (eval p.decls Copy.memory n) control c
        [.value v] (fr, w) = o.atFrame fr
  /-- effects.without-panic: a call of a function limited by `without panic`, and a run whose
  `main` is, panics only with `overflow` or `deadlock` (`Program.PanicsKeptBy`). -/
  panics : p.PanicsKeptBy (·.panic) true false fuel input
  /-- effects.without-overflow: a call of a function limited by `without panic, overflow`,
  and a run whose `main` is, panics only with `deadlock` (`Program.PanicsKeptBy`). -/
  overflows : p.PanicsKeptBy (fun l => l.panic && l.overflow) false false fuel input
  /-- effects.without-overflow: a call of a function limited by `without overflow`, and a run
  whose `main` is, never panics with `overflow` (`Program.PanicsKeptBy`). -/
  overflowsAlone : p.PanicsKeptBy (·.overflow) false true fuel input
  /-- facts.without-div: a call of a function limited by `without div`, on arguments whose
  values at its non-escaping parameters are function values that halt, through which its body
  may call with no `div` of its own (facts.div), and a run whose `main` is limited, halts
  (`Program.HaltsKept`). -/
  halts : p.HaltsKept input
  /-- facts.without-alloc: a call of a function limited by `without alloc`, on arguments that
  allocate nothing when called, and a run whose `main` is limited, run in the counting evaluator
  as the reference interpreter runs them, with no allocation counted (`Program.AllocsKept`). -/
  allocs : p.AllocsKept fuel input
  /-- facts.capabilities and facts.without: a call of a function limited by `without` a
  capability, on arguments and from a state whose function values are clear of it, and a run whose
  `main` is limited, ask the outside nothing through a native of the capability, whatever its
  answers, and for `console` write nothing and leave the input unread (`Program.CapsKept`). For
  `spawn`, they start no task (`Program.StartsNone`). -/
  caps : p.CapsKept fuel input ∧ p.StartsNone fuel input
  /-- facts.io-and-capabilities: a call of a function value whose type's row reads as no `io`,
  on arguments of its parameter types, from any typed state, keeps the world's output, standard
  error and input, and so does the rest of each performance it makes, resumed in a typed world
  with a value of the type its operation gives, from that world (`call_keeps`). -/
  quietCalls : ∀ (n : Nat) {Γ : Ctx} {η : REnv} {f : Value} {passed : List Passed}
      {ps : List (Mode × Ty)} {result : Ty} {ρ : Row} {γ : Copy.State},
      Value.Typed p.decls f ((Ty.fn ps result ρ).close η) → STy.io ∉ ρ.close η →
      Passed.Typed p.decls Γ η passed ps → State.Typed p.decls γ Γ η →
      (Eval.call p.decls Copy.memory (eval p.decls Copy.memory n) f passed γ).KeepsIo p.decls
        ⟨ρ.close η, fun _ => False, performsOf p.decls (ρ.close η)⟩ γ.2.io
  /-- facts.io-and-capabilities: a run whose `main`'s row holds no `io` ends with nothing
  written to its output or its standard error, its whole input unread, and nothing asked of the
  outside through a capability (`Program.WellTyped.quiet`). -/
  quiet : p.row.io = false → ∀ w ∈ (p.runCopy fuel input).world,
    w.out = "" ∧ w.err = "" ∧ w.input = input ∧ w.asked = []
  /-- std.no-panics-by-default, std.list-sorting and std.clamp-and-sum: the natives of the
  calculus panic only with the kinds their paragraphs name; the native sort gives the elements
  again, in order of their keys and stably; `clamp`'s natives keep a NaN, and on integers let
  `hi` win when `lo > hi`; and, of std.maps and std.str-search, `insert` keeps a map's order and
  `find` gives the first occurrence (`Natives.kept`). A property of the evaluator, whatever the
  program. -/
  natives : Natives.Kept
  /-- facts.what-proofs-change: a release build, which drops the checks that the marks of a body
  name wherever the analysis proves every mark of the body (`Expr.verified`), runs `main` as the
  reference interpreter does, to the same outcome (`Program.runRelease_eq`): no check it drops
  fails. A property of the evaluator and the analysis, whether the program is accepted or not. It is
  about the analysis of this model (`Stilt.Analysis`), and not about the compiler's. The export
  writes no mark, so for an exported program the two runs are the same by definition. -/
  release : p.runRelease fuel input = p.runCopy fuel input
  /-- Each use of a function with constructor parameters, an instance, is made of types, and
  each constructor parameter's constructor has one impl of each trait of its bounds, which holds
  the trait's members at the constructor (`Kinds.Checked.kept`). It is about `Program.kinds`, what
  the program writes of its constructor traits, which nothing here relates to `Program.decls`, the
  instances that run. -/
  kinds : p.kinds.Kept
  /-- Each value parameter reads as the constant that the use gives it, instances are made of
  types, types determine value arguments and are equal only where they are the same at every
  choice, and a constant argument is the value its expression runs to
  (`Program.ValueParams.kept`). -/
  valueParams : p.ValueParamsKept
  /-- What the checks of a `match`'s arms say is so (`Decls.ArmsKept`): an arm found never to match
  is never the one that runs (patterns.unreachable-arms), an `if let` covers every value
  (expressions.if-let-matching), and one whose pattern is found to cover its type never runs its
  `else` (expressions.if-let-always). -/
  arms : p.decls.ArmsKept
  /-- Anonymous record types of the same fields are one type (records.anonymous-types), and their
  values hold their fields in the alphabetical order of their names (records.field-order,
  `Decls.AnonymousRecords.kept`). -/
  anonymous : p.decls.AnonymousKept
  /-- Each literal of an array gives an array of its type's size (generics.array-literals), and a
  write to an element keeps the number of elements (`Program.ArrayLiterals.kept`). -/
  arrays : p.ArraysKept

/-- **Soundness**: every run of an accepted program, on every input, keeps the promises. -/
def Soundness : Prop :=
  ∀ (p : Program) (fuel : Nat) (input : String), p.Accepted → p.Promises fuel input

/-- **Soundness**, proved. A run's `ended` is a panic, or a raise after a `resume`. 2027.1.0, and the
compiler before its fix, let that raise leave the `with`, and so break `typed` (handlers.with). -/
theorem soundness : Soundness := fun p fuel input h =>
  ⟨typeSoundness p fuel input h.wellTyped, inPlaceAgreement p fuel input h.wellTyped h.exclusive,
    fun _ hw _ hf hb => h.heldNames.aliased hw hf hb,
    (inPlaceAgreement p fuel input h.wellTyped h.exclusive).trans
      (Windows.shows_windows (Windows.cases_of (Windows.declsChecked_of h.wellTyped h.exclusive
        h.viewsRead h.viewsContained)) (Windows.main_distinctParams h.wellTyped) h.exclusive.2
        h.viewsRead h.viewsContained fuel input),
    modesAgreement p fuel input h.wellTyped h.exclusive, h.wellTyped.cycles fuel input,
    p.keepsHeld,
    fun n _ _ _ _ _ _ hf hγ => continuations_stay h.wellTyped.typedDecls n hf hγ,
    fun n _ _ _ _ _ _ hρ hf hγ rest => task_aside h.wellTyped.typedDecls n hρ hf hγ rest,
    fun n _ _ _ hγ _ hx calls hc => parallel_eq_sequential h.wellTyped.typedDecls n hγ hx calls hc,
    fun w => ⟨fun hc hv hs => h.oneShot.clause w fuel hc hv hs, h.oneShot.main w fuel⟩,
    fun w n _ hb ts rs _ hs => h.locks.block w n hb ts rs hs,
    fun w n _ hf τ ts rs _ hs => h.lazyLocks.call w n hf τ ts rs hs,
    fun n _ _ _ _ _ hf hγ => lazy_unobservable h.wellTyped.typedDecls n hf hγ,
    fun rb hrb n s hs => h.projections.yields rb hrb n s hs,
    fun _ control c v w => callAs_unseen p.decls _ control c v w,
    Program.PanicKeptBy.kept h.panicLimits h.wellTyped h.exclusive fuel input,
    Program.PanicKeptBy.kept h.overflowLimits h.wellTyped h.exclusive fuel input,
    Program.PanicKeptBy.kept h.overflowAloneLimits h.wellTyped h.exclusive fuel input,
    h.divLimits.kept h.wellTyped h.exclusive input, h.allocLimits.kept fuel input,
    ⟨h.capLimits.kept fuel input, h.capLimits.startsNone fuel input⟩,
    fun n _ _ _ _ _ _ _ _ hf hio hp hγ =>
      call_keeps (h.wellTyped.typedDecls.quiet n) h.wellTyped.typedDecls hf hp hio _ hγ,
    fun hio => h.wellTyped.quiet hio fuel input, Natives.kept,
    Program.runRelease_eq p fuel input, h.kinds.kept, h.valueParams.kept h.wellTyped.decls,
    h.wellTyped.decls.armsKept, h.anonymous.kept, h.arrayLiterals.kept h.arrays⟩

end Stilt
