import Stilt.Counts.Examples
import Stilt.Counts.InPlace

/-!
# Storage of a binding's own, by example

A function limited by `without alloc` swaps two elements of its parameter. Its caller holds the list
twice. With a copy at the call, the claim holds, and the function copies nothing. Without it, the
claim is refused, and the function's first write copies the list.
-/

namespace Stilt

namespace Counts

namespace Examples

/-- A claim given as a table: by function, what each place's registers are, then what it returns. -/
def table (t : List (List (List Nat) × List Nat)) : Claims where
  held f pc := (t.getD f default).1.getD pc []
  gives f := (t.getD f default).2

/-- `main` makes `xs = [3, 1]` and `ys = xs`, calls `swapped(inout xs)`, and prints `ys[0]` and
`xs[0]`. When `copies`, it copies first the argument that something else holds. -/
def swapping (copies : Bool) : Prog := [
  [.num 0 3, .num 1 1, .node 2 [0, 1], .copy 3 2, if copies then .own 2 else .jump 5,
    .call 1 [2] [2], .num 0 0, .part 1 3 0, .print 1, .part 1 2 0, .print 1, .ret []],
  [.num 1 0, .num 2 1, .part 3 0 1, .part 4 0 2, .set 0 1 4, .set 0 2 3, .ret [0]]]

/-- `swapped` holds its parameter's storage throughout, and gives it back. -/
def claim : Claims := table [
  ([[], [], [], [2], [], [2], [2], [2], [2], [2], [2], [2]], []),
  ([[0], [0], [0], [0], [0], [0], [0]], [0])]

theorem claim_holds : claim.Holds (swapping true) := Claims.check_holds (by decide +kernel)

example : claim.check (swapping false) = false := by decide +kernel

/-- `swapped` is limited, and `main`, which makes a list and copies it, isn't. -/
def quiet (fn : Nat) (P : Prog) : Bool :=
  ((P.getD fn []).zipIdx.all fun (i, pc) => i.quiet (claim.held fn pc))

theorem quiet_limits {fn : Nat} {P : Prog} (h : quiet fn P = true) : claim.Limits P fn := by
  intro pc i hi
  obtain ⟨c, hc, hi⟩ := Option.bind_eq_some_iff.1 hi
  simp only [quiet, List.all_eq_true, List.getD_eq_getElem?_getD, hc, Option.getD_some] at h
  exact h (i, pc) (List.mem_zipIdx_iff_getElem?.2 hi)

theorem swapped_limited : claim.Limits (swapping true) 1 := quiet_limits (by decide +kernel)

example : quiet 0 (swapping true) = false := by decide +kernel

-- Both programs show the same. Where the body of `swapped` starts, the copy is made in the one,
-- and is yet to make in the other, whose body makes it.
example : means (swapping true) 20 [] = (none, true, ⟨[3, 1], []⟩) := by decide +kernel
example : means (swapping false) 20 [] = (none, true, ⟨[3, 1], []⟩) := by decide +kernel
example : (objects (runs (swapping true) never 6 []).2.mem).1 = 2 := by decide +kernel
example : (objects (runs (swapping true) never 13 []).2.mem).1 = 2 := by decide +kernel
example : (objects (runs (swapping false) never 6 []).2.mem).1 = 1 := by decide +kernel
example : (objects (runs (swapping false) never 13 []).2.mem).1 = 2 := by decide +kernel

/-- Every step of `swapped` makes no object, whenever cycles are collected. -/
example (sched : Nat → Bool) (n : Nat) (input : List Int64) (f : Frame Builds.Word) (fs)
    (st : State Mem Builds.Word) (he : (runs (swapping true) sched n input).2.frames = f :: fs)
    (hf : f.fn = 1) (h : step counted (swapping true) (runs (swapping true) sched n input).2 =
      .ok st) : st.mem.heap.length = (runs (swapping true) sched n input).2.mem.heap.length :=
  limited_makes_nothing claim_holds sched n input he (hf ▸ swapped_limited) h

end Examples

end Counts

end Stilt
