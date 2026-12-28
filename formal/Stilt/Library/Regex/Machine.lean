import Stilt.Library.Regex.Program
import Stilt.Library.Lists.Searching

/-!
# The machine that runs a pattern's program

`search`, `add` and `holds` of `std.regex`, on the scalar values of a text (std.regex). The
machine steps a list of threads over the text, one position at a time and never back.

`add` calls itself, and its marks end it, since it goes on only from an instruction that has no
mark at the position for as many repetitions that have matched nothing yet. Here it takes as
many turns as there are marks, and one, which `add_spec` of `Stilt.Library.Regex.Order` shows to
be enough.
-/

namespace Stilt.Library.Regex

/-- The positions that a thread saved, `none` for the `-1` of the source. -/
abbrev Slots := List (Option Nat)

structure Thread where
  pc : Nat
  slots : Slots
  deriving DecidableEq, Repr

/-- For each mark, the last position whose list it joined. -/
abbrev Marks := List (Option Nat)

/-- Whether one of `ranges` holds `x`. -/
def among (ranges : List (Nat × Nat)) (x : Nat) : Bool :=
  ranges.any fun r => decide (r.1 ≤ x) && decide (x ≤ r.2)

/-- `within(ranges, x)`, which looks at each of a few ranges, and among more, by halves for the
first that doesn't end before `x`. -/
def within (ranges : List (Nat × Nat)) (x : Nat) : Bool :=
  if ranges.length ≤ 8 then among ranges x
  else match Lists.get ranges (Id.run (Lists.partitionPoint ranges fun r => pure (decide (r.2 < x)))) with
  | some r => decide (r.1 ≤ x)
  | none => false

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

/-- Whether a thread waits at the instruction, which reads a scalar value or ends a match. -/
def Op.waits : Op → Bool
  | .cls _ | .done => true
  | _ => false

/-- The loop of `nesting`: the repetitions around an instruction, and the most so far. -/
def deeper (st : Nat × Nat) : Op → Nat × Nat
  | .enter => (st.1 + 1, max st.2 (st.1 + 1))
  | .leave _ => (st.1 - 1, st.2)
  | _ => st

/-- `nesting(program)`. -/
def nesting (P : List Op) : Nat := (P.foldl deeper (0, 0)).2

/-- `pc * levels + (match op { Class(_) | Done => 0, _ => fresh })`. -/
def markOf (L : Nat) (op : Op) (pc fresh : Nat) : Nat := pc * L + if op.waits then 0 else fresh

section
variable (P : List Op) (L : Nat) (points : List Nat)

/-- `add(program, levels, inout list, inout marks, t, fresh, points, i)`. -/
def add (i : Nat) : Nat → Thread → Nat → List Thread × Marks → List Thread × Marks
  | 0, _, _, st => st
  | n + 1, t, d, (list, marks) => match P[t.pc]? with
    | none => (list, marks)
    | some op =>
      if marks.length ≤ markOf L op t.pc d ∨ marks[markOf L op t.pc d]? = some (some i) then
        (list, marks)
      else
        let marks := marks.set (markOf L op t.pc d) (some i)
        match op with
        | .jump to => add i n ⟨to, t.slots⟩ d (list, marks)
        | .split a b => add i n ⟨b, t.slots⟩ d (add i n ⟨a, t.slots⟩ d (list, marks))
        | .save k => add i n ⟨t.pc + 1, t.slots.set k (some i)⟩ d (list, marks)
        | .assert w =>
          if holds w points i then add i n ⟨t.pc + 1, t.slots⟩ d (list, marks) else (list, marks)
        | .enter => add i n ⟨t.pc + 1, t.slots⟩ (d + 1) (list, marks)
        | .leave e => add i n ⟨if 0 < d then e else t.pc + 1, t.slots⟩ (d - 1) (list, marks)
        | .cls _ | .done => (list ++ [t], marks)

/-- `c.is_some_and(|x| within(ranges, x))`, for the scalar value at `i`. -/
def hit (rs : List (Nat × Nat)) (i : Nat) : Bool := points[i]?.any (within rs)

/-- The loop `for t in now`, which steps each thread over the scalar value at `i`, and the
slots of the first thread that is done. -/
def turn (i : Nat) : List Thread → List Thread × Marks → (List Thread × Marks) × Option Slots
  | [], st => (st, none)
  | t :: ts, st => match P[t.pc]? with
    | some .done => (st, some t.slots)
    | some (.cls rs) =>
      turn i ts (if hit points rs i then
          add P L points (i + 1) (P.length * L + 1) ⟨t.pc + 1, t.slots⟩ 0 st
        else st)
    | _ => turn i ts st

/-- The loop of `search`, with a turn for each position from `i` to the text's length. -/
def loop (empty : Slots) : Nat → Nat → List Thread → Marks → Option Slots → Option Slots
  | 0, _, _, _, found => found
  | n + 1, i, now, marks, found =>
    if now = [] ∧ found ≠ none then found
    else
      let r := turn P L points i now ([], marks)
      let found := r.2.or found
      let next := if found = none ∧ i < points.length then
          add P L points (i + 1) (P.length * L + 1) ⟨0, empty⟩ 0 r.1
        else r.1
      loop empty n (i + 1) next.1 next.2 found

/-- `search`, given `levels`. -/
def searchWith (empty : Slots) (start : Nat) : Option Slots :=
  let st := add P L points start (P.length * L + 1) ⟨0, empty⟩ 0
    ([], List.replicate (P.length * L) none)
  loop P L points empty (points.length + 1 - start) start st.1 st.2 none

/-- `search(re, points, from, groups)`, whose `empty` has the slots that `groups` asks for. -/
def search (empty : Slots) (start : Nat) : Option Slots :=
  searchWith P (nesting P + 1) points empty start

/-! ## At most one thread for each instruction -/

/-- The number of marks that aren't at the position `i`. -/
def unmarked (i : Nat) (marks : Marks) : Nat := marks.countP (· != some i)

theorem unmarked_set {i m : Nat} {marks : Marks} (h : m < marks.length)
    (hm : marks[m]? ≠ some (some i)) :
    unmarked i (marks.set m (some i)) + 1 = unmarked i marks := by
  have hp : (marks[m] != some i) = true := by
    rw [List.getElem?_eq_getElem h] at hm
    simpa using fun he => hm (by rw [he])
  have h1 := List.countP_set (p := (· != some i)) (a := some i) h
  have h2 : 0 < marks.countP (· != some i) :=
    List.countP_pos_iff.2 ⟨_, List.getElem_mem h, hp⟩
  unfold unmarked
  rw [h1, hp]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Each thread of a list waits at an instruction of its own, whose mark is at the position. -/
def Listed (i : Nat) (st : List Thread × Marks) : Prop :=
  (st.1.map Thread.pc).Nodup ∧ ∀ t ∈ st.1, t.pc < P.length ∧ st.2[t.pc * L]? = some (some i)

variable {P L points}

theorem Listed.set {i m : Nat} {list : List Thread} {marks : Marks} (h : Listed P L i (list, marks))
    (hm : m < marks.length) : Listed P L i (list, marks.set m (some i)) := by
  refine ⟨h.1, fun t ht => ⟨(h.2 t ht).1, ?_⟩⟩
  rw [List.getElem?_set]
  split
  · rfl
  · exact (h.2 t ht).2

theorem add_listed (i : Nat) : ∀ (n : Nat) (t : Thread) (d : Nat) (st : List Thread × Marks),
    Listed P L i st → Listed P L i (add P L points i n t d st)
  | 0, _, _, _, h => h
  | n + 1, t, d, (list, marks), h => by
    unfold add
    split
    · exact h
    rename_i op hop
    split
    · exact h
    rename_i hc
    obtain ⟨hl, hm⟩ := not_or.1 hc
    have hs := h.set (m := markOf L op t.pc d) (by omega)
    dsimp only
    split
    · exact add_listed i n _ _ _ hs
    · exact add_listed i n _ _ _ (add_listed i n _ _ _ hs)
    · exact add_listed i n _ _ _ hs
    · split
      · exact add_listed i n _ _ _ hs
      · exact hs
    · exact add_listed i n _ _ _ hs
    · exact add_listed i n _ _ _ hs
    all_goals
      have hk : ∀ op : Op, op.waits = true → markOf L op t.pc d = t.pc * L := fun op h => by
        unfold markOf; rw [ite_eq_left h, Nat.add_zero]
      rw [hk _ rfl] at hl hm hs ⊢
      have hp : t.pc < P.length := (List.getElem?_eq_some_iff.1 hop).1
      refine ⟨?_, fun u hu => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨h.1, by simp, fun a ha b hb => ?_⟩
        cases List.mem_singleton.1 hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
        intro he
        exact hm (by rw [← he]; exact (h.2 u hu).2)
      · rcases List.mem_append.1 hu with hu | hu
        · exact hs.2 u hu
        · cases List.mem_singleton.1 hu
          exact ⟨hp, by rw [List.getElem?_set_self (by omega)]⟩

theorem turn_listed (i : Nat) (ts : List Thread) (st : List Thread × Marks)
    (h : Listed P L (i + 1) st) : Listed P L (i + 1) (turn P L points i ts st).1 := by
  induction ts generalizing st with
  | nil => exact h
  | cons t ts ih =>
    unfold turn
    split
    · exact h
    · split
      · exact ih _ (add_listed _ _ _ _ _ h)
      · exact ih _ h
    · exact ih _ h

theorem Listed.length_le {i : Nat} {st : List Thread × Marks} (h : Listed P L i st) :
    st.1.length ≤ P.length := by
  have := h.1.length_le_of_subset (l₂ := List.range P.length) fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h.2 t ht).1
  simpa using this

/-- The list that the machine goes on with at the next position holds at most one thread for
each instruction, whatever the pattern and the text (std.regex).

Missing from std.regex: the time of one step, which grows with the logarithm of the ranges of a
class, with the quantifiers one inside another whose part may match nothing, and with the groups
of the pattern where a function keeps them. -/
theorem threads_le (i : Nat) (now : List Thread) (marks : Marks) (empty : Slots) (n : Nat) :
    (turn P L points i now ([], marks)).1.1.length ≤ P.length ∧
      (add P L points (i + 1) n ⟨0, empty⟩ 0 (turn P L points i now ([], marks)).1).1.length ≤
        P.length := by
  have h := turn_listed (P := P) (L := L) (points := points) i now ([], marks)
    ⟨List.nodup_nil, fun _ h => by cases h⟩
  exact ⟨h.length_le, (add_listed _ _ _ _ _ h).length_le⟩

end

end Stilt.Library.Regex
