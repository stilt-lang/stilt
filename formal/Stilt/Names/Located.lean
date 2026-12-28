/-!
# A line and a column name one place

A panic's report gives a line and a column, both from 1, and the column counts scalar values, a
tab as one (program.panic-location). This file proves that they name one place of the file: from
the two numbers, `find` gives back the offset that they were computed from (`find_place`), so two
operations at different places are never reported at one (`place_injective`), and a later place has
a later line, or the same line and a later column (`place_later`).

The way of counting matters. A column that counted what a terminal draws, where a combining mark
takes no room, would give two places the same numbers (`drawn_clash`).
-/

namespace Stilt.Names.Located

/-- The line and the column after reading `before`, from the line and the column `at_`. -/
def after (at_ : Nat × Nat) : List Char → Nat × Nat
  | [] => at_
  | c :: cs => after (if c = '\n' then (at_.1 + 1, 1) else (at_.1, at_.2 + 1)) cs

/-- The line and the column of the scalar value at the offset `i` of the text
(program.panic-location).

Missing from program.panic-location: which expression performs an operation, and the call that a
panic inside `std` is at. -/
def place (text : List Char) (i : Nat) : Nat × Nat := after (1, 1) (text.take i)

/-- A place is before another in the order of lines, then of columns. -/
def Before (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

theorem Before.trans {a b c : Nat × Nat} (h : Before a b) (h' : Before b c) : Before a c := by
  unfold Before at *
  omega

theorem Before.irrefl {a : Nat × Nat} (h : Before a a) : False := by
  unfold Before at h
  omega

theorem after_append (a : Nat × Nat) (xs ys : List Char) :
    after a (xs ++ ys) = after (after a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Reading one more scalar value, a newline or not, goes to a later place. -/
theorem after_later (a : Nat × Nat) {xs : List Char} (h : xs ≠ []) : Before a (after a xs) := by
  induction xs generalizing a with
  | nil => exact absurd rfl h
  | cons x xs ih =>
      have one : Before a (if x = '\n' then (a.1 + 1, 1) else (a.1, a.2 + 1)) := by
        unfold Before
        split
        · exact .inl (Nat.lt_succ_self _)
        · exact .inr ⟨rfl, Nat.lt_succ_self _⟩
      cases xs with
      | nil => exact one
      | cons y ys => exact one.trans (ih _ (by simp))

/-- A later offset is a later place, in the order of lines and columns. -/
theorem place_later {text : List Char} {i j : Nat} (h : i < j) (hj : j ≤ text.length) :
    Before (place text i) (place text j) := by
  have split_ : text.take j = text.take i ++ (text.drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
  unfold place
  rw [split_, after_append]
  apply after_later
  intro e
  have := congrArg List.length e
  simp only [List.length_take, List.length_drop, List.length_nil] at this
  omega

/-- No two places of a file have the same line and column. -/
theorem place_injective {text : List Char} {i j : Nat} (hi : i ≤ text.length)
    (hj : j ≤ text.length) (h : place text i = place text j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
  · have later := place_later hlt hj
    rw [h] at later
    exact later.irrefl.elim
  · rfl
  · have later := place_later hlt hi
    rw [h] at later
    exact later.irrefl.elim

/-- The first offset from `i` on that has the given line and column, as an editor that is sent to
them looks for it. -/
def find (text : List Char) (p : Nat × Nat) : Option Nat :=
  (List.range (text.length + 1)).find? fun i => place text i == p

/-- A reader of the report finds the operation: the line and the column give back the offset. -/
theorem find_place {text : List Char} {i : Nat} (hi : i ≤ text.length) :
    find text (place text i) = some i := by
  unfold find
  cases h : (List.range (text.length + 1)).find? fun j => place text j == place text i with
  | none =>
      have := List.find?_eq_none.mp h i (List.mem_range.mpr (by omega))
      simp at this
  | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
      have he : place text j = place text i := by simpa using List.find?_some h
      have e := place_injective (Nat.le_of_lt_succ hj) hi he
      rw [e]

/-- Both numbers are at least 1. -/
theorem place_pos (text : List Char) (i : Nat) :
    1 ≤ (place text i).1 ∧ 1 ≤ (place text i).2 := by
  suffices h : ∀ (xs : List Char) (a : Nat × Nat), 1 ≤ a.1 → 1 ≤ a.2 →
      1 ≤ (after a xs).1 ∧ 1 ≤ (after a xs).2 from h _ _ (Nat.le_refl 1) (Nat.le_refl 1)
  intro xs
  induction xs with
  | nil => exact fun _ h1 h2 => ⟨h1, h2⟩
  | cons x xs ih =>
      intro a h1 h2
      simp only [after]
      split
      · exact ih _ (Nat.le_succ_of_le h1) (Nat.le_refl 1)
      · exact ih _ h1 (Nat.le_succ_of_le h2)

/-! ## Examples -/

/-- `b` after a tab is in column 2, and what follows a newline is in column 1 of the next line. -/
example : place ['\t', 'b', '\n', 'c'] 1 = (1, 2) ∧ place ['\t', 'b', '\n', 'c'] 3 = (2, 1) := by
  decide

/-- A column of what a terminal draws: a combining mark takes no room. -/
def drawn (text : List Char) (i : Nat) : Nat :=
  1 + ((text.take i).filter fun c => !(0x300 ≤ c.toNat && c.toNat < 0x370)).length

/-- With that column, the mark of `é` written as two scalar values and what comes after it are at
one place. -/
theorem drawn_clash :
    let text := ['e', Char.ofNat 0x301, 'x']
    drawn text 1 = drawn text 2 ∧ place text 1 ≠ place text 2 := by decide

end Stilt.Names.Located
