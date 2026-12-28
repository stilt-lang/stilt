import Stilt.Eval
import Stilt.Memory

/-!
# Handling performances

What a `with` does with the performances that reach it (handlers.with). A
handler is a record of closures, one for each operation of its effect, under
the operation's name. A performance of the handler's effect calls the closure
of its operation on the performance's argument, from the state the performance
left; any other performance goes on outward. The handler is installed again
around the rest of the block when it is resumed, so it is deep.

An operation's raise is its performance's alone (handlers.with): a body that raises
answers its performance with the error, which the performance raises where it stands, so
a `catch` around the performance takes it and the block goes on.

A handler written `handler E { … }` resumes the performance with the value its
body ends with (handlers.resuming). One written `handler E -> R { … }` takes
control: its body's value is the `with`'s, and `resume(v)` in it, a
performance of the reserved operation `Operation.resume`, runs the rest of the
block under the handler and gives the body the value that rest ends with; the
body then goes on, and whatever it ends with comes after the rest of the block,
on the frames the rest left, since the body reaches no place of the block
(handlers.resuming-keeps-exclusivity), in the world the body left. So what a
body writes to the world stays written however it ends. A body that never resumes ends the
`with` from the state the performance left, every call between ended as on a
raise (handlers.call-that-handler-ends). A body that raises before it resumes is over, and
the rest of the block, where the performance raises, gives the `with`'s value. Once
it has resumed, its performance is over, and a raise that leaves it ends the
program (`Ending.raisedAfterResume`).
-/

namespace Stilt

variable {σ α : Type}

/-- An outcome of a handler's body as the `with`'s, on the frames of the state
`s` the rest of the block left: the body reached no place of the block, so the
frames are the block's, and the world is the one the body ended in. -/
def Outcome.lift (M : Memory σ) (s : σ) : Outcome σ α → Outcome σ α
  | .done a s' => .done a (M.setWorld s (M.world s'))
  | .raised e s' => .raised e (M.setWorld s (M.world s'))
  | .jumped j s' => .jumped j (M.setWorld s (M.world s'))
  | .ended k s' => .ended k (M.setWorld s (M.world s'))
  | .performed op v s' k => .performed op v (M.setWorld s (M.world s')) fun w x => (k w x).lift M s
  | .outOfFuel => .outOfFuel
  | .stuck => .stuck

/-- The outcome of the body of a handler that takes control: each `resume(v)`
runs `resume v x`, the rest of the block under the handler in the body's world
`x`, and the body goes on from the value that rest ends with, in the world it
left, after it; every other performance goes on outward (handlers.resuming). `resumed`
says whether the body has resumed. A raise before that is the performance's, which
runs the rest of the block from it, and one after it ends the program
(handlers.raise-after-resume). -/
def Outcome.runBody (M : Memory σ) (resume : Answer → World → Outcome σ Value) (resumed : Bool) :
    Outcome σ Value → Outcome σ Value
  | .performed op u s k =>
    if op = Operation.resume then
      (resume (.value u) (M.world s)).bind fun r s' =>
        ((k (.value r) (M.world s')).runBody M resume true).lift M s'
    else .performed op u s fun w x => (k w x).runBody M resume resumed
  | .raised e s => if resumed then .ended .raisedAfterResume s else resume (.error e) (M.world s)
  | o => o

/-- The rest `f` after the body of a handler that resumes: the body's value answers its
performance, and so does the error that it raises (handlers.with). -/
def Outcome.answer {β : Type} : Outcome σ Value → (Answer → σ → Outcome σ β) → Outcome σ β
  | .done v s, f => f (.value v) s
  | .raised e s, f => f (.error e) s
  | .jumped j s, _ => .jumped j s
  | .ended k s, _ => .ended k s
  | .performed op v s k, f => .performed op v s fun w x => (k w x).answer f
  | .outOfFuel, _ => .outOfFuel
  | .stuck, _ => .stuck

/-- The clause of a handler for an operation: the field of that name. -/
def Value.clause? : Value → Name → Option Value
  | .record _ fields, op => fields.lookup op
  | _, _ => none

/-- The outcome of a `with`'s block, its performances of `effect` handled by
`handler`, which takes control when `control` holds; `call c v s` calls the
clause `c` on the argument `v` from the state `s` (handlers.with). A resuming
clause's value or error answers the performance in the world the clause's call ended in. -/
def Outcome.handleWith (M : Memory σ) (effect : Name) (control : Bool) (handler : Value)
    (call : Value → Value → σ → Outcome σ Value) : Outcome σ Value → Outcome σ Value
  | .performed op v s k =>
    if op.effect = effect then
      match handler.clause? op.name with
      | none => .stuck
      | some c =>
        if control then
          (call c v s).runBody M (resumed := false) fun u x => (k u x).handleWith M effect control handler call
        else (call c v s).answer fun w s' => (k w (M.world s')).handleWith M effect control handler call
    else .performed op v s fun w x => (k w x).handleWith M effect control handler call
  | o => o

namespace Eval

variable {σ : Type}

/-- Performs `op` on `v`: the rest, once answered in a world, gives the value or raises the
error that it got, from the frames the performance left, in that world
(handlers.performing-operation and handlers.with). -/
def perform (M : Memory σ) (op : Operation) (v : Value) : Eval σ Value := fun s =>
  .performed op v s fun
    | .value w, x => .done w (M.setWorld s x)
    | .error e, x => .raised e (M.setWorld s x)

/-- Runs `m` with `handler` installed for `effect` (handlers.with). -/
def handleWith (M : Memory σ) (effect : Name) (control : Bool) (handler : Value)
    (call : Value → Value → Eval σ Value) (m : Eval σ Value) : Eval σ Value := fun s =>
  (m s).handleWith M effect control handler call

end Eval

end Stilt
