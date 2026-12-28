import Stilt.Library.Lists.Slices

/-!
# `Deque`

A double-ended queue is two lists, `head` in reverse order and then `tail` (std.deque). Each
function acts on `toList` as it would on one list, and the elements that `pop_front` and
`pop_back` move between the two lists are, over any sequence of operations, at most twice as
many as the operations and the difference of the lists' lengths at its start.
-/

namespace Stilt.Library

open Lists

/-- `Deque<T>`. -/
structure Deque (T : Type) where
  head : List T := []
  tail : List T := []
  deriving DecidableEq, Repr

namespace Deque

variable {T : Type}

/-- `Deque.from_list(xs)`. -/
def fromList (xs : List T) : Deque T := { head := [], tail := xs }

def len (d : Deque T) : Int := Lists.len d.head + Lists.len d.tail

def isEmpty (d : Deque T) : Bool := d.head.isEmpty && d.tail.isEmpty

/-- `d.push_front(x)` and the functions after it give the deque that they leave. -/
def pushFront (d : Deque T) (x : T) : Deque T := { d with head := push d.head x }

def pushBack (d : Deque T) (x : T) : Deque T := { d with tail := push d.tail x }

/-- What `pop_front` does before it takes the last element of `head`. -/
def fillHead (d : Deque T) : Deque T :=
  if d.head.isEmpty then
    let k := (Lists.len d.tail + 1).tdiv 2
    { head := reversed (take d.tail k), tail := skip d.tail k }
  else d

/-- What `pop_back` does before it takes the last element of `tail`. -/
def fillTail (d : Deque T) : Deque T :=
  if d.tail.isEmpty then
    let elements := reversed d.head
    let k := (Lists.len elements).tdiv 2
    { head := reversed (take elements k), tail := skip elements k }
  else d

def popFront (d : Deque T) : Option T × Deque T :=
  let d := fillHead d
  match pop d.head with
  | some (x, head) => (some x, { d with head })
  | none => (none, d)

def popBack (d : Deque T) : Option T × Deque T :=
  let d := fillTail d
  match pop d.tail with
  | some (x, tail) => (some x, { d with tail })
  | none => (none, d)

def front (d : Deque T) : Option T := (last d.head).or (first d.tail)

def back (d : Deque T) : Option T := (last d.tail).or (first d.head)

def toList (d : Deque T) : List T := concat (reversed d.head) d.tail

/-! ## As one list -/

/-- The elements are those of `head` in reverse order, then those of `tail` (std.deque).

Missing from std.deque: the impls of `Eq`, `Ord`, `Hash` and `Show`. -/
theorem toList_eq (d : Deque T) : toList d = d.head.reverse ++ d.tail := by
  rw [toList, concat_eq, reversed_eq]

theorem toList_fromList (xs : List T) : toList (fromList xs) = xs := by simp [toList_eq, fromList]

theorem len_eq (d : Deque T) : len d = Lists.len (toList d) := by
  simp [toList_eq, len, Lists.len]

theorem isEmpty_eq (d : Deque T) : isEmpty d = (toList d).isEmpty := by
  obtain ⟨h, t⟩ := d; cases h <;> cases t <;> simp [toList_eq, isEmpty]

theorem toList_pushFront (d : Deque T) (x : T) : toList (pushFront d x) = x :: toList d := by
  simp [toList_eq, pushFront, push]

theorem toList_pushBack (d : Deque T) (x : T) : toList (pushBack d x) = toList d ++ [x] := by
  simp [toList_eq, pushBack, push]

/-- Moving half of the elements changes no element's place, and leaves something in `head`
when there is something. -/
theorem fillHead_spec (d : Deque T) :
    toList (fillHead d) = toList d ∧ ((fillHead d).head = [] → toList d = []) := by
  unfold fillHead
  split
  · rename_i h
    rw [List.isEmpty_iff] at h
    simp only [toList_eq, h, reversed_eq, take_eq, skip_eq, List.reverse_reverse,
      List.take_append_drop, List.reverse_nil, List.nil_append, true_and, List.reverse_eq_nil_iff,
      List.take_eq_nil_iff, Lists.len]
    rintro (hk | hk)
    · rw [half_nonneg (by omega)] at hk
      rw [← List.length_eq_zero_iff]; omega
    · exact hk
  · rename_i h
    exact ⟨rfl, fun h' => absurd (by simp [h']) h⟩

theorem fillTail_spec (d : Deque T) :
    toList (fillTail d) = toList d ∧ ((fillTail d).tail = [] → toList d = []) := by
  unfold fillTail
  split
  · rename_i h
    rw [List.isEmpty_iff] at h
    simp only [toList_eq, h, reversed_eq, take_eq, skip_eq, List.reverse_reverse,
      List.take_append_drop, List.append_nil, true_and, List.drop_eq_nil_iff,
      List.length_reverse, Lists.len, List.reverse_eq_nil_iff]
    intro hk
    rw [half_natCast] at hk
    rw [← List.length_eq_zero_iff]; omega
  · rename_i h
    exact ⟨rfl, fun h' => absurd (by simp [h']) h⟩

/-- `pop_front()` takes the first element out (std.deque). -/
theorem popFront_eq (d : Deque T) :
    (popFront d).1 = (toList d).head? ∧ toList (popFront d).2 = (toList d).tail := by
  obtain ⟨h1, h2⟩ := fillHead_spec d
  unfold popFront
  simp only []
  cases hp : pop (fillHead d).head with
  | none =>
    have h2 := h2 (pop_eq_none.1 hp)
    simp [h1, h2]
  | some p =>
    obtain ⟨x, head⟩ := p
    have hh := pop_eq_some.1 hp
    rw [← h1]
    simp [toList_eq, hh, push]

/-- `pop_back()` takes the last element out (std.deque). -/
theorem popBack_eq (d : Deque T) :
    (popBack d).1 = (toList d).getLast? ∧ toList (popBack d).2 = (toList d).dropLast := by
  obtain ⟨h1, h2⟩ := fillTail_spec d
  unfold popBack
  simp only []
  cases hp : pop (fillTail d).tail with
  | none =>
    have h2 := h2 (pop_eq_none.1 hp)
    simp [h1, h2]
  | some p =>
    obtain ⟨x, tail⟩ := p
    have hh := pop_eq_some.1 hp
    rw [← h1]
    simp only [toList_eq, hh, push, ← List.append_assoc]
    simp

theorem front_eq (d : Deque T) : front d = (toList d).head? := by
  obtain ⟨h, t⟩ := d
  simp only [front, toList_eq, last_eq, first_eq, List.head?_append, List.head?_reverse]

theorem back_eq (d : Deque T) : back d = (toList d).getLast? := by
  obtain ⟨h, t⟩ := d
  simp only [back, toList_eq, last_eq, first_eq, List.getLast?_append, List.getLast?_reverse]

/-! ## The cost of moving elements -/

/-- An operation that changes a deque. -/
inductive Op (T : Type) where
  | pushFront (x : T)
  | pushBack (x : T)
  | popFront
  | popBack

def Op.run (d : Deque T) : Op T → Deque T
  | .pushFront x => d.pushFront x
  | .pushBack x => d.pushBack x
  | .popFront => d.popFront.2
  | .popBack => d.popBack.2

/-- How many elements the operation moves between the two lists or within one: all of them when
the list that it takes from is empty. -/
def Op.moved (d : Deque T) : Op T → Nat
  | .popFront => if d.head.isEmpty then d.tail.length else 0
  | .popBack => if d.tail.isEmpty then d.head.length else 0
  | _ => 0

def moved (d : Deque T) : List (Op T) → Nat
  | [] => 0
  | op :: ops => op.moved d + moved (op.run d) ops

/-- How far the two lists' lengths are apart. -/
def apart (d : Deque T) : Nat := (d.head.length - d.tail.length) + (d.tail.length - d.head.length)

theorem moved_step (d : Deque T) (op : Op T) :
    op.moved d + apart (op.run d) ≤ apart d + 2 := by
  obtain ⟨h, t⟩ := d
  cases op with
  | pushFront x => simp only [Op.moved, Op.run, pushFront, apart, push, List.length_append, List.length_singleton]; omega
  | pushBack x => simp only [Op.moved, Op.run, pushBack, apart, push, List.length_append, List.length_singleton]; omega
  | popFront =>
    simp only [Op.moved, Op.run, popFront]
    cases hp : pop (fillHead ⟨h, t⟩).head with
    | none =>
      have h2 := (fillHead_spec ⟨h, t⟩).2 (pop_eq_none.1 hp)
      simp only [toList_eq, List.append_eq_nil_iff, List.reverse_eq_nil_iff] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp [fillHead, apart, take_eq, skip_eq, reversed_eq]
    | some p =>
      obtain ⟨x, head⟩ := p
      have hh := congrArg List.length (pop_eq_some.1 hp)
      simp only [push, List.length_append, List.length_singleton] at hh
      cases h with
      | nil =>
        simp only [fillHead, List.isEmpty_nil, ↓reduceIte, reversed_eq, take_eq,
          List.length_reverse, List.length_take, Lists.len] at hh
        rw [half_nonneg (by omega)] at hh
        simp only [fillHead, List.isEmpty_nil, ↓reduceIte, skip_eq, apart, List.length_drop,
          Lists.len, List.length_nil]
        rw [half_nonneg (by omega)]
        omega
      | cons a h =>
        simp only [fillHead, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] at hh
        simp only [fillHead, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, apart,
          List.length_cons]
        omega
  | popBack =>
    simp only [Op.moved, Op.run, popBack]
    cases hp : pop (fillTail ⟨h, t⟩).tail with
    | none =>
      have h2 := (fillTail_spec ⟨h, t⟩).2 (pop_eq_none.1 hp)
      simp only [toList_eq, List.append_eq_nil_iff, List.reverse_eq_nil_iff] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp [fillTail, apart, take_eq, skip_eq, reversed_eq]
    | some p =>
      obtain ⟨x, tail⟩ := p
      have hh := congrArg List.length (pop_eq_some.1 hp)
      simp only [push, List.length_append, List.length_singleton] at hh
      cases t with
      | nil =>
        simp only [fillTail, List.isEmpty_nil, ↓reduceIte, reversed_eq, skip_eq,
          List.length_reverse, List.length_drop, Lists.len, half_natCast, Int.toNat_natCast] at hh
        simp only [fillTail, List.isEmpty_nil, ↓reduceIte, take_eq, reversed_eq, apart,
          List.length_reverse, List.length_take, Lists.len, List.length_nil, half_natCast,
          Int.toNat_natCast]
        omega
      | cons a t =>
        simp only [fillTail, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] at hh
        simp only [fillTail, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, apart,
          List.length_cons]
        omega

/-- A sequence of `n` operations on a deque moves at most `2 n` elements, and as many more as
the deque's two lists were apart, so it takes time proportional to `n` from an empty deque
(std.deque). -/
theorem moved_le (d : Deque T) (ops : List (Op T)) : moved d ops ≤ apart d + 2 * ops.length := by
  induction ops generalizing d with
  | nil => simp [moved]
  | cons op ops ih =>
    have := moved_step d op
    have := ih (op.run d)
    simp only [moved, List.length_cons]
    omega

end Deque

end Stilt.Library
