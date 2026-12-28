import Stilt.Library.Regex.Choices

/-!
# The texts that a pattern matches

`Lang` says which parts of a text a pattern matches, whatever it prefers (std.regex-syntax).
-/

namespace Stilt.Library.Regex

/-- `n` repetitions, one after another. -/
def Power (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ m, R i m ∧ Power R n m j

section
variable (points : List Nat)

mutual

/-- The pattern matches the text from the position `i` to the position `j`. -/
def Lang : Node → Nat → Nat → Prop
  | .empty, i, j => i = j
  | .chars rs, i, j => hit points rs i = true ∧ j = i + 1
  | .seq items, i, j => LangSeq items i j
  | .either options, i, j => LangEither options i j
  | .group _ inner, i, j => Lang inner i j
  | .rep inner min none _, i, j => ∃ n, min ≤ n ∧ Power (Lang inner) n i j
  | .rep inner min (some max) _, i, j => ∃ n, min ≤ n ∧ n ≤ max ∧ Power (Lang inner) n i j
  | .test w, i, j => holds w points i = true ∧ i = j

def LangSeq : List Node → Nat → Nat → Prop
  | [], i, j => i = j
  | n :: ns, i, j => ∃ m, Lang n i m ∧ LangSeq ns m j

/-- There is at least one alternative. -/
def LangEither : List Node → Nat → Nat → Prop
  | [], i, j => i = j
  | [n], i, j => Lang n i j
  | n :: o :: ns, i, j => Lang n i j ∨ LangEither (o :: ns) i j

end

end

/-! ## Where a part ends -/

variable {points : List Nat}

/-- A part ends where it starts, or later in the text. -/
def Forward (points : List Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ i j, R i j → i ≤ j ∧ (j ≤ points.length ∨ j = i)

theorem Power.forward {R : Nat → Nat → Prop} (h : Forward points R) (n : Nat) :
    Forward points (Power R n) := by
  induction n with
  | zero => intro i j hp; cases hp; exact ⟨Nat.le_refl _, .inr rfl⟩
  | succ n ih =>
    rintro i j ⟨m, h1, h2⟩
    have := h i m h1
    have := ih m j h2
    omega

theorem hit_lt {rs : List (Nat × Nat)} {i : Nat} (h : hit points rs i = true) :
    i < points.length := by
  rcases Nat.lt_or_ge i points.length with hl | hl
  · exact hl
  · unfold hit at h
    rw [List.getElem?_eq_none hl] at h; cases h

mutual

theorem lang_forward : ∀ (n : Node), Forward points (Lang points n)
  | .empty => fun i j h => by simp only [Lang] at h; omega
  | .test _ => fun i j h => by simp only [Lang] at h; omega
  | .chars rs => fun i j h => by
    simp only [Lang] at h
    have := hit_lt h.1; omega
  | .seq items => fun i j h => by rw [Lang] at h; exact langSeq_forward items i j h
  | .either options => fun i j h => by rw [Lang] at h; exact langEither_forward options i j h
  | .group _ inner => fun i j h => by rw [Lang] at h; exact lang_forward inner i j h
  | .rep inner min none _ => fun i j h => by
    simp only [Lang] at h
    obtain ⟨n, -, h⟩ := h
    exact Power.forward (lang_forward inner) n i j h
  | .rep inner min (some max) _ => fun i j h => by
    simp only [Lang] at h
    obtain ⟨n, -, -, h⟩ := h
    exact Power.forward (lang_forward inner) n i j h

theorem langSeq_forward : ∀ (ns : List Node), Forward points (LangSeq points ns)
  | [] => fun i j h => by simp only [LangSeq] at h; omega
  | n :: ns => fun i j h => by
    simp only [LangSeq] at h
    obtain ⟨m, h1, h2⟩ := h
    have := lang_forward n i m h1
    have := langSeq_forward ns m j h2
    omega

theorem langEither_forward : ∀ (ns : List Node), Forward points (LangEither points ns)
  | [] => fun i j h => by simp only [LangEither] at h; omega
  | [n] => fun i j h => by simp only [LangEither] at h; exact lang_forward n i j h
  | n :: o :: ns => fun i j h => by
    simp only [LangEither] at h
    rcases h with h | h
    · exact lang_forward n i j h
    · exact langEither_forward (o :: ns) i j h

end

end Stilt.Library.Regex
