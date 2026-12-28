import Stilt.Tasks.Order.Same

/-!
# Threads in order, by example

Small programs of tasks that write, read stdin, reach a shared number and panic, each run in its
sequential order and in others.
-/

namespace Stilt

namespace Order

namespace Examples

/-- A task's code, over one shared number. -/
inductive Script where
  | write (text : String) (rest : Script)
  /-- Reads a line, and writes it. -/
  | echo (rest : Script)
  /-- `when total { total = total * a + b }`. -/
  | change (a b : Nat) (rest : Script)
  /-- Writes the shared number, read in a `when`. -/
  | total (rest : Script)
  | spawn (task rest : Script)
  /-- Waits for the last task started, and writes the number it gave. -/
  | await (rest : Script)
  | give (n : Nat)
  | panic

/-- Whether a script reaches the shared number. -/
def Script.holds : Script → Bool
  | .write _ k | .echo k | .await k => k.holds
  | .change .. | .total _ => true
  | .spawn t k => t.holds || k.holds
  | .give _ | .panic => false

/-- A script and the last task it started. -/
structure State where
  script : Script
  last : Id := []

def act (s : State) : Act State Nat Nat :=
  match s.script with
  | .write x k => .write x { s with script := k }
  | .echo k => .read fun line => { s with script := .write (line.getD "") k }
  | .change a b k => .shared fun n => (n * a + b, { s with script := k })
  | .total k => .shared fun n => (n, { s with script := .write (toString n) k })
  | .spawn t k => .spawn ⟨t, []⟩ fun i => ⟨k, i⟩
  | .await k => .await s.last fun n => { s with script := .write (toString n) k }
  | .give n => .done n
  | .panic => .stop 101

def lang : Lang State Nat Nat where
  act := act
  holds s := s.script.holds
  quiet s h := by
    obtain ⟨s, i⟩ := s
    cases s <;> simp_all [act, Act.Quiet, Script.holds]

def start (s : Script) : Run State Nat Nat := begin ⟨s, []⟩ ⟨["one", "two"], 0⟩

/-- The run of a script whose threads step in the order that `sched` gives, by their positions. -/
def shows (s : Script) (sched : List Nat) : Bool × Option Nat × List String :=
  ((lang.run sched (start s)).ended, (lang.run sched (start s)).shows)

/-- The sequential run of a script. -/
def inOrder (s : Script) (n : Nat) : Bool × Option Nat × List String :=
  ((lang.sequential n (start s)).ended, (lang.sequential n (start s)).shows)

/-- `task.spawn(|| print("task"))`, then `print("rest")`. -/
def two : Script := .spawn (.write "task" (.give 0)) (.write "rest" (.give 0))

example : inOrder two 5 = (true, none, ["task", "rest"]) := by decide
-- The rest writes and ends first: nothing shows until the task has ended.
example : shows two [0, 1, 1] = (false, none, []) := by decide
example : shows two [0, 1, 1, 0] = (false, none, ["task"]) := by decide
example : shows two [0, 1, 1, 0, 0] = (true, none, ["task", "rest"]) := by decide

/-- Both read a line: the rest waits for the task to end. -/
def readers : Script := .spawn (.echo (.give 0)) (.echo (.give 0))

example : (lang.stepAt 1 (lang.run [0] (start readers))).isNone := by decide
example : shows readers [0, 1, 1, 0, 1, 0, 0, 1, 1, 1] = (true, none, ["one", "two"]) := by decide

/-- `when total { total = total * 2 + 1 }` in the task, and `total = total + 3` in the rest, which
would give another number in the other order: the rest waits. -/
def shared : Script := .spawn (.change 2 1 (.give 0)) (.change 1 3 (.total (.give 0)))

example : (lang.stepAt 1 (lang.run [0] (start shared))).isNone := by decide
example : shows shared [0, 1, 1, 0, 1, 0, 1, 1, 1, 1] = (true, none, ["4"]) := by decide
example : (0 * 2 + 1) * 1 + 3 ≠ (0 * 1 + 3) * 2 + 1 := by decide

/-- A task that only writes doesn't keep the rest from the shared number. -/
def apart : Script := .spawn (.write "task" (.give 0)) (.change 1 3 (.total (.give 0)))

example : shows apart [0, 1, 1, 1, 1] = (false, none, []) := by decide
example : shows apart [0, 1, 1, 1, 1, 0, 0] = (true, none, ["task", "3"]) := by decide

/-- A task that panics after the rest has written: that text never shows. -/
def panics : Script := .spawn (.write "task" .panic) (.write "rest" (.give 0))

example : inOrder panics 3 = (true, some 101, ["task"]) := by decide
example : shows panics [0, 1, 1, 0, 0] = (true, some 101, ["task"]) := by decide

/-- An `await` waits for its task, and gives what it ended with. -/
def awaits : Script := .spawn (.write "task" (.give 7)) (.await (.give 0))

example : (lang.stepAt 1 (lang.run [0] (start awaits))).isNone := by decide
example : shows awaits [0, 1, 0, 1, 0, 1, 1, 1] = (true, none, ["task", "7"]) := by decide

/-- Whatever the schedule of `shared`. -/
example (sched : List Nat) (h : (lang.run sched (start shared)).ended = true) :
    (lang.run sched (start shared)).shows = (none, ["4"]) :=
  ((same (L := lang) ⟨shared, []⟩ ⟨["one", "two"], 0⟩ 9 (by decide) sched).2.1 h).trans (by decide)

end Examples

end Order

end Stilt
