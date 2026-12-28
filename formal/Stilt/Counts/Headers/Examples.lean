import Stilt.Counts.Headers

/-!
# Headers, by example

A write to the list that a tuple's second word holds, through a pointer that the program computes.
With the origin of that pointer right, a build that keeps headers reads what was written. With the
origin that 2027.1.0 gave it, the first word alone, it reads the old list: `t.1[i] = 9` was lost.
-/

namespace Stilt

namespace Counts

namespace Headers

/-- What a build knows before each statement of code without jumps. -/
def flow (B : Build) (code : List Move) (pc : Nat) : Known :=
  (code.take pc).foldl (Known.after B.first B.org) {}

def Move.jumps : Move → Bool
  | .jump _ | .branch _ _ => true
  | _ => false

/-- What `flow` gives fits, for code without jumps whose origins do. -/
theorem flow_fits {B : Build} {code : List Move} (hj : ∀ i ∈ code, i.jumps = false)
    (ho : ∀ i ∈ code, B.org.Fits B.first i) : B.Fits code (flow B code) where
  start := rfl
  origins := ho
  flows pc i hi to hto := by
    have ht : Build.targets i pc = [pc + 1] := by
      have := hj i (List.mem_of_getElem? hi)
      cases i <;> first | rfl | cases this
    rw [ht] at hto
    rw [List.mem_singleton.1 hto, flow, List.take_add_one, hi, Option.toList_some,
      List.foldl_append]
    exact ⟨fun _ => id, fun _ => id⟩

namespace Examples

/-- `t` is the places 0 and 1, whose lists are `[7]` and `[5]`, and `u`, the place 2, holds the
second list too. -/
def memory : Mem where
  places p := match p with
    | 0 => .list 0
    | 1 | 2 => .list 1
    | _ => .num 0
  regs _ := .num 0
  lists := [[.num 7], [.num 5]]

/-- `t.1[0]`, then `t[i][0] = 9` with `i` 1, then `t.1[0]` again, in register 9. -/
def written : List Move := [
  .addr 1 0, .field 2 1 1, .load 3 2, .get 4 3 0,
  .num 6 1, .index 5 1 6, .slot 7 5 0, .num 8 9, .store 7 8,
  .load 3 2, .get 9 3 0]

/-- A build of it, which takes the pointer in register 5 to lead where `o` says. Its test of a
write finds that something else holds each list. -/
def build (o : Origin) : Build where
  first p := if p ≤ 1 then 0 else p
  org x := match x with
    | 1 => .place 0
    | 2 => .place 1
    | 5 => o
    | 7 => .apart
    | _ => .unknown
  test _ _ := false

/-- What register 9 holds at the end. -/
def reads (o : Origin) (know : Nat → Known) : Option Datum :=
  ((build o).run written know 20 0 memory fun _ => (0, 0)).map (·.2.regs 9)

-- Where the pointer leads is right: to any word of `t`.
example : ∀ i ∈ written, (build (.within 0)).org.Fits (build (.within 0)).first i := by decide

theorem written_fits : (build (.within 0)).Fits written (flow (build (.within 0)) written) :=
  flow_fits (by decide) (by decide)

example : reads (.within 0) (fun _ => {}) = some (.num 9) := by decide
example : reads (.within 0) (flow (build (.within 0)) written) = some (.num 9) := by decide

-- To its first word alone is wrong, and the check refuses it: the build kept the header of
-- `t.1` across the write, and read the list that `u` holds.
example : (build (.place 0)).org.Fits (build (.place 0)).first (.index 5 1 6) = false := by decide
example : reads (.place 0) (flow (build (.place 0)) written) = some (.num 5) := by decide

-- Before the write, the build does know the header of `t.1`, and after it doesn't.
example : Key.place 1 ∈ (flow (build (.within 0)) written 6).held := by decide
example : Key.place 1 ∉ (flow (build (.within 0)) written 7).held := by decide

end Examples

end Headers

end Counts

end Stilt
