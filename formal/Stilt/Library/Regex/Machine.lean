import Stilt.Library.Regex.Program

/-!
# The machine that runs a pattern's program

`search`, `add` and `holds` of `std.regex`, on the scalar values of a text (std.regex). The
machine steps a list of threads over the text, one position at a time and never back.

`add` calls itself, and its marks end it, since it goes on only from an instruction that has no
mark at the position. Here it takes as many turns as the program has instructions, and one,
which `add_spec` of `Stilt.Library.Regex.Order` shows to be enough.
-/

namespace Stilt.Library.Regex

/-- The positions that a thread saved, `none` for the `-1` of the source. -/
abbrev Slots := List (Option Nat)

structure Thread where
  pc : Nat
  slots : Slots
  deriving DecidableEq, Repr

/-- For each instruction, the last position whose list it joined. -/
abbrev Marks := List (Option Nat)

/-- Whether `x` lies in one of `ranges`. -/
def within (ranges : List (Nat × Nat)) (x : Nat) : Bool :=
  ranges.any fun r => decide (r.1 ≤ x) && decide (x ≤ r.2)

def word : List (Nat × Nat) := [(48, 57), (65, 90), (95, 95), (97, 122)]

def isWord (c : Option Nat) : Bool := within word (c.getD 32)

/-- `points.get(i - 1)`. -/
def before (points : List Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 => points[i]?

/-- `holds(which, points, i)`, for `^`, `$`, `\b` and `\B`. -/
def holds (which : Nat) (points : List Nat) (i : Nat) : Bool :=
  let boundary := isWord (before points i) != isWord points[i]?
  if which = 0 then i == 0 else if which = 1 then i == points.length
  else if which = 2 then boundary else !boundary

section
variable (P : List Op) (points : List Nat)

/-- `add(program, inout list, inout marks, t, points, i)`. -/
def add (i : Nat) : Nat → Thread → List Thread × Marks → List Thread × Marks
  | 0, _, st => st
  | n + 1, t, (list, marks) =>
    if marks.length ≤ t.pc ∨ marks[t.pc]? = some (some i) then (list, marks)
    else
      let marks := marks.set t.pc (some i)
      match P[t.pc]? with
      | some (.jump to) => add i n ⟨to, t.slots⟩ (list, marks)
      | some (.split a b) => add i n ⟨b, t.slots⟩ (add i n ⟨a, t.slots⟩ (list, marks))
      | some (.save k) => add i n ⟨t.pc + 1, t.slots.set k (some i)⟩ (list, marks)
      | some (.assert w) =>
        if holds w points i then add i n ⟨t.pc + 1, t.slots⟩ (list, marks) else (list, marks)
      | _ => (list ++ [t], marks)

/-- `c.is_some_and(|x| within(ranges, x))`, for the scalar value at `i`. -/
def hit (rs : List (Nat × Nat)) (i : Nat) : Bool := points[i]?.any (within rs)

/-- The loop `for t in now`, which steps each thread over the scalar value at `i`, and the
slots of the first thread that is done. -/
def turn (i : Nat) : List Thread → List Thread × Marks → (List Thread × Marks) × Option Slots
  | [], st => (st, none)
  | t :: ts, st => match P[t.pc]? with
    | some .done => (st, some t.slots)
    | some (.cls rs) =>
      turn i ts (if hit points rs i then add P points (i + 1) (P.length + 1) ⟨t.pc + 1, t.slots⟩ st
        else st)
    | _ => turn i ts st

/-- The loop of `search`, with a turn for each position from `i` to the text's length. -/
def loop (empty : Slots) : Nat → Nat → List Thread → Marks → Option Slots → Option Slots
  | 0, _, _, _, found => found
  | n + 1, i, now, marks, found =>
    if now = [] ∧ found ≠ none then found
    else
      let r := turn P points i now ([], marks)
      let found := r.2.or found
      let next := if found = none ∧ i < points.length then
          add P points (i + 1) (P.length + 1) ⟨0, empty⟩ r.1
        else r.1
      loop empty n (i + 1) next.1 next.2 found

/-- `search(re, points, from, groups)`, whose `empty` has the slots that `groups` asks for. -/
def search (empty : Slots) (start : Nat) : Option Slots :=
  let st := add P points start (P.length + 1) ⟨0, empty⟩ ([], List.replicate P.length none)
  loop P points empty (points.length + 1 - start) start st.1 st.2 none

/-! ## At most one thread for each instruction -/

/-- The number of instructions without a mark at the position `i`. -/
def unmarked (i : Nat) (marks : Marks) : Nat := marks.countP (· != some i)

theorem unmarked_set {i pc : Nat} {marks : Marks} (h : pc < marks.length)
    (hm : marks[pc]? ≠ some (some i)) :
    unmarked i (marks.set pc (some i)) + 1 = unmarked i marks := by
  have hp : (marks[pc] != some i) = true := by
    rw [List.getElem?_eq_getElem h] at hm
    simpa using fun he => hm (by rw [he])
  have h1 := List.countP_set (p := (· != some i)) (a := some i) h
  have h2 : 0 < marks.countP (· != some i) :=
    List.countP_pos_iff.2 ⟨_, List.getElem_mem h, hp⟩
  unfold unmarked
  rw [h1, hp]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  omega

theorem add_threads (i : Nat) : ∀ (n : Nat) (t : Thread) (st : List Thread × Marks),
    (add P points i n t st).1.length + unmarked i (add P points i n t st).2 ≤
      st.1.length + unmarked i st.2 ∧ (add P points i n t st).2.length = st.2.length
  | 0, _, _ => ⟨Nat.le_refl _, rfl⟩
  | n + 1, t, (list, marks) => by
    unfold add
    split
    · exact ⟨Nat.le_refl _, rfl⟩
    · rename_i hc
      have hc := not_or.1 hc
      have hu := unmarked_set (i := i) (by omega) hc.2
      have hl : (marks.set t.pc (some i)).length = marks.length := List.length_set
      dsimp only
      split
      · rename_i to _
        have := add_threads i n ⟨to, t.slots⟩ (list, marks.set t.pc (some i))
        dsimp only at this ⊢; omega
      · rename_i a b _
        have h1 := add_threads i n ⟨a, t.slots⟩ (list, marks.set t.pc (some i))
        have h2 := add_threads i n ⟨b, t.slots⟩
          (add P points i n ⟨a, t.slots⟩ (list, marks.set t.pc (some i)))
        dsimp only at h1 h2 ⊢; omega
      · rename_i k _
        have := add_threads i n ⟨t.pc + 1, t.slots.set k (some i)⟩ (list, marks.set t.pc (some i))
        dsimp only at this ⊢; omega
      · split
        · have := add_threads i n ⟨t.pc + 1, t.slots⟩ (list, marks.set t.pc (some i))
          dsimp only at this ⊢; omega
        · dsimp only; omega
      · rw [List.length_append]; simp only [List.length_singleton]; omega

theorem turn_threads (i : Nat) (ts : List Thread) (st : List Thread × Marks) :
    (turn P points i ts st).1.1.length + unmarked (i + 1) (turn P points i ts st).1.2 ≤
      st.1.length + unmarked (i + 1) st.2 ∧
      (turn P points i ts st).1.2.length = st.2.length := by
  induction ts generalizing st with
  | nil => exact ⟨Nat.le_refl _, rfl⟩
  | cons t ts ih =>
    unfold turn
    split
    · exact ⟨Nat.le_refl _, rfl⟩
    · split
      · have h1 := add_threads P points (i + 1) (P.length + 1) ⟨t.pc + 1, t.slots⟩ st
        have h2 := ih (add P points (i + 1) (P.length + 1) ⟨t.pc + 1, t.slots⟩ st)
        omega
      · exact ih st
    · exact ih st

/-- The list that the machine goes on with at the next position holds at most one thread for
each instruction, whatever the pattern and the text (std.regex).

Missing from std.regex: the time of one step, which grows with the ranges of a class and with
the groups of the pattern. -/
theorem threads_le (i : Nat) (now : List Thread) (marks : Marks) (h : marks.length = P.length)
    (empty : Slots) :
    (turn P points i now ([], marks)).1.1.length ≤ P.length ∧
      (add P points (i + 1) (P.length + 1) ⟨0, empty⟩ (turn P points i now ([], marks)).1).1.length ≤
        P.length := by
  have h1 := turn_threads P points i now ([], marks)
  have h2 := add_threads P points (i + 1) (P.length + 1) ⟨0, empty⟩ (turn P points i now ([], marks)).1
  have h3 : unmarked (i + 1) marks ≤ marks.length := List.countP_le_length
  simp only [List.length_nil] at h1
  omega

end

end Stilt.Library.Regex
