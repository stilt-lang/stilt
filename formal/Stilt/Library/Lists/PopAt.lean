import Stilt.Library.Base

/-!
# Taking an element out of a list

`pop_at(i)` moves each element after `i` one place back, then drops the last (std.list-changes).
Its source tests every index before it uses it, so it can't panic.
-/

namespace Stilt.Library.Lists

variable {T : Type}

/-- The loop `for j in i..self.len()` of `pop_at`, with `n` turns left. -/
def shift : Nat → Nat → Nat → List T → List T
  | 0, _, _, xs => xs
  | n + 1, to, j, xs =>
    shift n j (j + 1) (if h : to < xs.length ∧ j < xs.length then xs.set to (xs[j]'h.2) else xs)

/-- `xs.pop_at(i)`: what it gives, and the list that it leaves. -/
def popAt (xs : List T) (i : Int) : Option T × List T :=
  match get xs i with
  | none => (none, xs)
  | some x => (some x, (shift (len xs - i).toNat i.toNat i.toNat xs).dropLast)

theorem length_shift (n to j : Nat) (xs : List T) : (shift n to j xs).length = xs.length := by
  induction n generalizing to j xs with
  | zero => rfl
  | succ n ih =>
    unfold shift
    rw [ih]
    split
    · rw [List.length_set]
    · rfl

theorem getElem?_shift (n to : Nat) (xs : List T) (h : to + 1 + n = xs.length) (k : Nat) :
    (shift n to (to + 1) xs)[k]? = if k < to then xs[k]? else if k < to + n then xs[k + 1]? else xs[k]? := by
  induction n generalizing to xs with
  | zero =>
    unfold shift
    by_cases h1 : k < to <;> simp [h1]
  | succ n ih =>
    unfold shift
    have hb : to < xs.length ∧ to + 1 < xs.length := by omega
    rw [dite_eq_left hb, ih (to + 1) _ (by rw [List.length_set]; omega)]
    by_cases h1 : k < to
    · rw [ite_eq_left (by omega), ite_eq_left h1, List.getElem?_set_ne (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k = to
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_left (by omega), List.getElem?_set_self hb.1,
          List.getElem?_eq_getElem hb.2]
      · rw [ite_eq_right (by omega)]
        by_cases h3 : k < to + (n + 1)
        · rw [ite_eq_left (by omega), ite_eq_left h3, List.getElem?_set_ne (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h3, List.getElem?_set_ne (by omega)]

/-- `pop_at(i)` of a valid index gives element `i` in a `Some`, and takes it out of the list.
Of any other, it gives `None` and leaves the list as it was (std.list-changes). -/
theorem popAt_spec (xs : List T) :
    (∀ (i : Nat) (h : i < xs.length), popAt xs i = (some xs[i], xs.eraseIdx i)) ∧
      ∀ i : Int, ¬ (0 ≤ i ∧ i < len xs) → popAt xs i = (none, xs) := by
  refine ⟨fun i h => ?_, fun i h => by unfold popAt; rw [get_eq_none.2 h]⟩
  unfold popAt
  rw [get_natCast, List.getElem?_eq_getElem h]
  dsimp only
  have hn : (len xs - (i : Int)).toNat = xs.length - i - 1 + 1 := by unfold len; omega
  rw [hn, Int.toNat_natCast]
  unfold shift
  rw [dite_eq_left ⟨h, h⟩, List.set_getElem_self]
  congr 1
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_dropLast, length_shift, List.getElem?_eraseIdx,
    getElem?_shift _ _ _ (by omega)]
  by_cases h1 : k < i
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : k < xs.length - 1
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, List.getElem?_eq_none (by omega)]

/-- `[1, 2].pop_at(2)` is `None`. -/
example : popAt [1, 2] 2 = (none, [1, 2]) ∧ popAt [1, 2, 3] 0 = (some 1, [2, 3]) := by decide

end Stilt.Library.Lists
