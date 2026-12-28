/-!
# Tasks on threads, and the order of what they do

The run of a program whose tasks each run on a thread, as `task.threads()` runs them
(tasks.same-output-under-every-handler), with every order in which the threads may take their
steps.

A run is the list of its threads in the order of the sequential run: a task that starts goes
before the rest of the code that started it. Each thread takes its steps alone, but for what the
runtime (`compiler/stilt-runtime/src/tasks`) makes it wait for:

- what a thread writes shows only once every thread before it has ended (`shown`);
- a read of stdin, a panic and an `exit` wait until every thread before has ended;
- a block of `when` waits until no thread before it may reach a shared value
  (shared.when-order);
- an `await` waits for its task.

The **sequential run** is the schedule that always takes a step of the first thread that hasn't
ended (`front`): a task that starts is that thread until it ends, so its code runs to its end
before the code after the `spawn` goes on (tasks.sequential-run).

`Stilt.Tasks.Order.Same` proves that every other schedule shows the same.
-/

namespace Stilt

namespace Order

/-- The name of a thread: the number of each `spawn` that leads to it. -/
abbrev Id := List Nat

/-- What a thread does next. `S` is the rest of a thread's code, `C` what the shared values hold
and `V` what a task ends with. -/
inductive Act (S C V : Type) where
  | write (text : String) (next : S)
  | read (next : Option String → S)
  /-- The start or the end of a block of `when`, or a whole block. -/
  | shared (block : C → C × S)
  | spawn (task : S) (next : Id → S)
  | await (task : Id) (next : V → S)
  | done (value : V)
  /-- A panic or an `exit`. -/
  | stop (status : Nat)

/-- An act that reaches no shared value and leads to no code that may. -/
def Act.Quiet {S C V : Type} (holds : S → Bool) : Act S C V → Prop
  | .write _ s => holds s = false
  | .read k => ∀ x, holds (k x) = false
  | .shared _ => False
  | .spawn s k => holds s = false ∧ ∀ i, holds (k i) = false
  | .await _ k => ∀ v, holds (k v) = false
  | .done _ | .stop _ => True

/-- The code of threads: what it does next, and whether it may ever reach a shared value, which
the runtime tells from what a task's function captures. -/
structure Lang (S C V : Type) where
  act : S → Act S C V
  holds : S → Bool
  quiet : ∀ s, holds s = false → (act s).Quiet holds

/-- What is left of a thread's code, or the value that it ended with. -/
inductive Code (S V : Type) where
  | going (rest : S)
  | ended (value : V)

/-- A thread: its name, how many tasks it has started, its code, and the text that goes out before
what it writes next. -/
structure Thread (S V : Type) where
  id : Id
  spawned : Nat
  code : Code S V
  text : List String

/-- What the threads share: the lines of stdin not read yet, and the shared values. -/
structure World (C : Type) where
  input : List String
  cells : C

/-- A run: its threads in the sequential order, what they share, and the status that a panic or an
`exit` ended it with. -/
structure Run (S C V : Type) where
  threads : List (Thread S V)
  world : World C
  over : Option Nat

variable {S C V : Type}

def Thread.over (t : Thread S V) : Bool := match t.code with | .going _ => false | .ended _ => true

/-- Whether a thread may still reach a shared value. -/
def Lang.reaches (L : Lang S C V) (t : Thread S V) : Bool :=
  match t.code with | .going s => L.holds s | .ended _ => false

/-- The value of the task `i`, if it is one of `ts` and has ended. -/
def value? (ts : List (Thread S V)) (i : Id) : Option V :=
  (ts.find? (·.id == i)).bind fun t => match t.code with | .going _ => none | .ended v => some v

/-- What the next step of the thread `t` puts in its place, when `before` are the threads before
it, or nothing while it waits. A panic or an `exit` gives the run's status. -/
def Lang.step (L : Lang S C V) (before : List (Thread S V)) (t : Thread S V) (w : World C) :
    Option (List (Thread S V) × World C × Option Nat) :=
  match t.code with
  | .ended _ => none
  | .going s =>
    match L.act s with
    | .write x s => some ([{ t with code := .going s, text := t.text ++ [x] }], w, none)
    | .read k =>
      if before.all (·.over) then
        some ([{ t with code := .going (k w.input.head?) }], { w with input := w.input.tail }, none)
      else none
    | .shared f =>
      if before.all (!L.reaches ·) then
        some ([{ t with code := .going (f w.cells).2 }], { w with cells := (f w.cells).1 }, none)
      else none
    | .spawn s k =>
      let i := t.id ++ [t.spawned]
      some ([⟨i, 0, .going s, t.text⟩, ⟨t.id, t.spawned + 1, .going (k i), []⟩], w, none)
    | .await i k => (value? before i).map fun v => ([{ t with code := .going (k v) }], w, none)
    | .done v => some ([{ t with code := .ended v }], w, none)
    | .stop n => if before.all (·.over) then some ([t], w, some n) else none

/-- A step of the thread at position `i`. A panic or an `exit` ends the run there: the threads
after it are gone. -/
def Lang.stepAt (L : Lang S C V) (i : Nat) (r : Run S C V) : Option (Run S C V) :=
  match r.over, r.threads[i]? with
  | none, some t => (L.step (r.threads.take i) t r.world).map fun (new, w, over) =>
      ⟨r.threads.take i ++ new ++ (if over.isSome then [] else r.threads.drop (i + 1)), w, over⟩
  | _, _ => none

/-- The position of the first thread that hasn't ended. -/
def front (r : Run S C V) : Nat := r.threads.findIdx (!·.over)

/-- A run under a schedule, which says which thread takes the next step. A thread that waits when
its turn comes does nothing. -/
def Lang.run (L : Lang S C V) : List Nat → Run S C V → Run S C V
  | [], r => r
  | i :: is, r => L.run is ((L.stepAt i r).getD r)

/-- `n` steps of the sequential run (tasks.sequential-run). -/
def Lang.sequential (L : Lang S C V) : Nat → Run S C V → Run S C V
  | 0, r => r
  | n + 1, r => L.sequential n ((L.stepAt (front r) r).getD r)

/-- What has gone out: what each thread wrote, up to the first that hasn't ended. -/
def shown : List (Thread S V) → List String
  | [] => []
  | t :: ts => t.text ++ if t.over then shown ts else []

/-- Whether a run has ended: by a panic or an `exit`, or with every thread. -/
def Run.ended (r : Run S C V) : Bool := r.over.isSome || r.threads.all (·.over)

/-- What a run shows: its status, when a panic or an `exit` ended it, and its output. -/
def Run.shows (r : Run S C V) : Option Nat × List String := (r.over, shown r.threads)

/-- A program before its first step. -/
def begin (main : S) (w : World C) : Run S C V := ⟨[⟨[], 0, .going main, []⟩], w, none⟩

end Order

end Stilt
