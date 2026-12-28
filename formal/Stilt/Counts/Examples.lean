import Stilt.Counts.Runs

/-!
# Runs over the counted heap, by example

Programs that write in place, that copy first, and that make a cycle, which counts alone leave and a
collection frees. Then builds that break a rule: one that writes without the test, one that copies a
reference without counting it, and one that frees what a cycle's objects reach. Each meets a fault,
or shows something else.
-/

namespace Stilt

namespace Counts

open Builds (Word)

namespace Examples

/-- What a program shows over the counted heap with the operations `O`. -/
def showsWith (O : Ops Mem Word) (P : Prog) (sched : Nat → Bool) (n : Nat) :
    Option Stop × Bool × World :=
  shown (run O P sched n (start ⟨[], [], []⟩ []))

/-- How many objects a program has made, and how many are left. -/
def objects (m : Mem) : Nat × Nat := (m.heap.length, (m.heap.filterMap id).length)

abbrev never : Nat → Bool := fun _ => false
abbrev always : Nat → Bool := fun _ => true

/-! ## Writes -/

/-- `xs = [1]`, `ys = xs`, `xs[0] = 5`, then prints `ys[0]` and `xs[0]`. -/
def aliased : Prog := [[
  .num 0 1, .node 1 [0], .copy 2 1, .num 3 0, .num 4 5, .set 1 3 4,
  .part 5 2 3, .print 5, .part 5 1 3, .print 5, .ret []]]

example : means aliased 11 [] = (none, true, ⟨[1, 5], []⟩) := by decide +kernel
example : showsWith counted aliased never 11 = (none, true, ⟨[1, 5], []⟩) := by decide +kernel

/-- The same without `ys`. -/
def unique : Prog := [[
  .num 0 1, .node 1 [0], .num 3 0, .num 4 5, .set 1 3 4, .part 5 1 3, .print 5, .ret []]]

-- The write copies the object that `ys` holds too, and writes in place the one that `xs` alone
-- holds. Both programs free all that they made.
example : objects (runs aliased never 11 []).2.mem = (2, 0) := by decide +kernel
example : objects (runs unique never 8 []).2.mem = (1, 0) := by decide +kernel

/-- A build whose writes make no test. -/
def untested : Ops Mem Word :=
  { counted with set := fun m x i w => do
      return (← m.edit x fun ws => (ws.set i.toInt.toNat w, [ws.getD i.toInt.toNat default]), x) }

example : (showsWith untested unique never 8).1 = none := by decide +kernel
example : (showsWith untested aliased never 11).1 = some .fault := by decide +kernel

/-- A build that copies a reference and doesn't count it. -/
def uncounted : Ops Mem Word := { counted with copy := fun m w => .ok (m, w) }

example : (showsWith uncounted aliased never 11).1 = some .fault := by decide +kernel

/-! ## Values built in the memory of another (values.consumed-parameters) -/

/-- `f(xs) = [xs[0], 7]`, whose last use of `xs` is there. `main` prints `f([1])[0]`, and first
keeps the list that it gives when `kept`. -/
def consumed (kept : Bool) : Prog := [
  [.num 0 1, .node 1 [0], if kept then .copy 2 1 else .num 2 0, .call 1 [1] [3], .num 4 0,
    .part 5 3 4, .print 5, .ret []],
  [.num 1 0, .part 2 0 1, .num 3 7, .rebuild 4 0 [2, 3], .ret [4]]]

example : means (consumed true) 13 [] = (none, true, ⟨[1], []⟩) := by decide +kernel
example : means (consumed false) 13 [] = (none, true, ⟨[1], []⟩) := by decide +kernel
example : objects (runs (consumed false) never 13 []).2.mem = (1, 0) := by decide +kernel
example : objects (runs (consumed true) never 13 []).2.mem = (2, 0) := by decide +kernel

/-! ## Cycles -/

/-- `s = Shared.new([])`, then a `when` that puts `[s]` in it, `rounds` times. -/
def cyclic : Prog := [[
  .node 0 [], .share 1 0, .node 2 [1], .swap 1 2, .num 1 0, .num 2 0, .print 1, .ret []]]

-- Counts alone leave the handle's object and the list, each held by the other. A collection frees
-- both, at the end or as soon as nothing else reaches them.
example : objects (runs cyclic never 8 []).2.mem = (3, 2) := by decide +kernel
example : objects (runs cyclic never 8 []).2.mem.collect = (3, 0) := by decide +kernel
example : objects (runs cyclic always 8 []).2.mem = (3, 0) := by decide +kernel
example : showsWith counted cyclic never 8 = showsWith counted cyclic always 8 := by decide +kernel

/-- A cycle that the program still holds, read after every collection. -/
def held : Prog := [[
  .node 0 [], .share 1 0, .node 2 [1], .swap 1 2, .num 2 0, .num 3 0, .swap 1 2, .len 4 2,
  .print 4, .ret []]]

example : showsWith counted held always 10 = (none, true, ⟨[1], []⟩) := by decide +kernel
example : objects (runs held always 10 []).2.mem.collect = (3, 0) := by decide +kernel

/-- A collection that takes the candidates for objects that nothing else holds. -/
def hasty : Ops Mem Word :=
  { counted with collect := fun m =>
      { m with
        heap := m.cands.foldl (fun h a => h.write a none) m.heap
        cands := [] } }

example : (showsWith hasty held always 10).1 = some .fault := by decide +kernel

end Examples

end Counts

end Stilt
