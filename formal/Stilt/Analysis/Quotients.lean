import Stilt.Analysis.Intervals

/-!
# Intervals of quotients and remainders

The interval of `a / b` and `a % b`, which truncate toward zero (numbers.division-and-remainder),
for a divisor proved at least 1 (facts.intervals): with `a` between `al` and `ah` and `b` between
`bl` and `bh`, `a / b` lies between `al / bh` and `ah / bl` when `al ≥ 0`, and otherwise its least
value is `al / bl` and its greatest `ah / bl` or, when `ah < 0`, `ah / bh`; `a % b` lies between
`max(al, 1 − bh)` and `min(ah, bh − 1)`, cut at 0 on the side where `a` has one sign. A bound that
the facts don't give is left out, as in every interval, and what the others say is kept: a
quotient or a remainder of an `a ≥ 0` is at least 0 whatever `b` is at most.
-/

namespace Stilt

/-- The lesser or greater of two bounds, or the one that is known. -/
def Option.either {α : Type} (f : α → α → α) : Option α → Option α → Option α
  | some a, some b => some (f a b)
  | some a, none => some a
  | none, b => b

namespace Interval

/-- The interval of `a / b` for `b` at least 1, and none when it isn't known to be. -/
def quot (a b : Interval) : Interval :=
  match b.1 with
  | some bl => if bl < 1 then (none, none) else
    (a.1.map fun al => if 0 ≤ al then (b.2.map al.tdiv).getD 0 else al.tdiv bl,
      a.2.map fun ah => if 0 ≤ ah then ah.tdiv bl else (b.2.map ah.tdiv).getD 0)
  | none => (none, none)

/-- The interval of `a % b` for `b` at least 1, and none when it isn't known to be. -/
def rem (a b : Interval) : Interval :=
  match b.1 with
  | some bl => if bl < 1 then (none, none) else
    (if a.1.any (0 ≤ ·) then some 0 else Option.either max a.1 (b.2.map (1 - ·)),
      if a.2.any (· ≤ 0) then some 0 else Option.either min a.2 (b.2.map (· - 1)))
  | none => (none, none)

/-- A quotient of a number that isn't negative by a greater divisor is no greater. -/
theorem tdiv_between {a a' b b' : Int} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 1 ≤ b) (hbb : b ≤ b') :
    0 ≤ a.tdiv b' ∧ a.tdiv b' ≤ a'.tdiv b := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have h0 : 0 ≤ a / b' := Int.ediv_nonneg ha (by omega)
  refine ⟨h0, (Int.le_ediv_iff_mul_le (by omega)).2 ?_⟩
  have h₁ := Int.mul_le_mul_of_nonneg_left hbb h0
  have h₂ := Int.ediv_mul_le a (b := b') (by omega)
  omega

/-- The same of numbers that aren't positive, whose quotients are the negations. -/
theorem tdiv_between_neg {a a' b b' : Int} (ha : a' ≤ 0) (haa : a ≤ a') (hb : 1 ≤ b) (hbb : b ≤ b') :
    a.tdiv b ≤ a'.tdiv b' ∧ a'.tdiv b' ≤ 0 := by
  have := tdiv_between (a := -a') (a' := -a) (by omega) (by omega) hb hbb
  rw [Int.neg_tdiv, Int.neg_tdiv] at this
  omega

variable {a b : Interval} {x y : Int}

theorem Has.quot (ha : a.Has x) (hb : b.Has y) : (a.quot b).Has (x.tdiv y) := by
  unfold Interval.quot
  split
  · rename_i bl hbl
    split
    · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    rename_i h1
    have hy := hb.1 _ hbl
    constructor
    · intro l hl
      simp only [Option.map_eq_some_iff] at hl
      obtain ⟨al, hal, rfl⟩ := hl
      have hx := ha.1 _ hal
      split
      · rename_i h0
        cases hbh : b.2 with
        | none => exact (tdiv_between (a := x) (a' := x) (by omega) (by omega) (b := 1) (by omega)
            (show 1 ≤ y by omega)).1
        | some bh => exact (tdiv_between h0 hx (by omega) (hb.2 _ hbh)).2
      · rcases Int.le_total 0 x with h | h
        · have := (tdiv_between_neg (a := al) (a' := al) (by omega) (by omega) (b := bl) (by omega)
            (Int.le_refl bl)).2
          have := (tdiv_between (a := x) (a' := x) h (by omega) (b := 1) (by omega)
            (show 1 ≤ y by omega)).1
          omega
        · exact (tdiv_between_neg h hx (by omega) hy).1
    · intro u hu
      simp only [Option.map_eq_some_iff] at hu
      obtain ⟨ah, hah, rfl⟩ := hu
      have hx := ha.2 _ hah
      split
      · rename_i h0
        rcases Int.le_total 0 x with h | h
        · exact (tdiv_between h hx (by omega) hy).2
        · have := (tdiv_between_neg (a := x) (a' := x) h (by omega) (b := 1) (by omega)
            (show 1 ≤ y by omega)).2
          have := (tdiv_between (a := ah) (a' := ah) h0 (by omega) (b := bl) (by omega)
            (Int.le_refl bl)).1
          omega
      · cases hbh : b.2 with
        | none => exact (tdiv_between_neg (a := x) (a' := x) (by omega) (by omega) (b := 1) (by omega)
            (show 1 ≤ y by omega)).2
        | some bh => exact (tdiv_between_neg (by omega) hx (by omega) (hb.2 _ hbh)).1
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- A remainder by a positive divisor: it is less than the divisor, and lies between 0 and the
number divided, on its side of 0. -/
theorem tmod_between {x y : Int} (hy : 1 ≤ y) : (0 ≤ x → 0 ≤ x.tmod y ∧ x.tmod y ≤ x) ∧
    (x ≤ 0 → x ≤ x.tmod y ∧ x.tmod y ≤ 0) ∧ 1 - y ≤ x.tmod y ∧ x.tmod y ≤ y - 1 := by
  have pos : ∀ {z : Int}, 0 ≤ z → 0 ≤ z.tmod y ∧ z.tmod y ≤ z ∧ z.tmod y ≤ y - 1 := by
    intro z hz
    rw [Int.tmod_eq_emod_of_nonneg hz]
    have h₁ := Int.emod_nonneg z (b := y) (by omega)
    have h₂ := Int.emod_lt_of_pos z (b := y) (by omega)
    have h₃ := Int.ediv_nonneg hz (show 0 ≤ y by omega)
    have h₄ := Int.emod_add_mul_ediv z y
    have h₅ := Int.mul_nonneg (show 0 ≤ y by omega) h₃
    omega
  rcases Int.le_total 0 x with h | h
  · have := pos h
    refine ⟨fun _ => ⟨this.1, this.2.1⟩, fun h0 => ?_, by omega, this.2.2⟩
    obtain rfl : x = 0 := by omega
    simp
  · have hn := pos (z := -x) (by omega)
    rw [Int.neg_tmod] at hn
    refine ⟨fun h0 => ?_, fun _ => by omega, by omega, by omega⟩
    obtain rfl : x = 0 := by omega
    simp

theorem Has.rem (ha : a.Has x) (hb : b.Has y) : (a.rem b).Has (x.tmod y) := by
  unfold Interval.rem
  split
  · rename_i bl hbl
    split
    · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    rename_i h1
    have hy := hb.1 _ hbl
    obtain ⟨hp, hn, hl, hu⟩ := tmod_between (x := x) (y := y) (by omega)
    have side : (0 ≤ x → 0 ≤ x.tmod y) ∧ (x ≤ 0 → x.tmod y ≤ 0) := ⟨fun h => (hp h).1, fun h => (hn h).2⟩
    have low : min x 0 ≤ x.tmod y ∧ x.tmod y ≤ max x 0 := by
      rcases Int.le_total 0 x with h | h
      · have := hp h; omega
      · have := hn h; omega
    constructor
    · intro l hl'
      simp only at hl'
      split at hl'
      · rename_i h0
        obtain ⟨al, hal, h0⟩ := (Option.any_eq_true _ _).1 h0
        have := ha.1 _ hal
        simp only [decide_eq_true_eq] at h0
        cases hl'
        exact side.1 (by omega)
      · rename_i h0
        cases hal : a.1 <;> cases hbh : b.2 <;> simp only [hal, hbh, Option.either, Option.map_none,
          Option.map_some, reduceCtorEq, Option.some.injEq, Option.any_some, decide_eq_true_eq] at hl' h0
        · have := hb.2 _ hbh; omega
        · have := ha.1 _ hal; omega
        · have := ha.1 _ hal; have := hb.2 _ hbh; omega
    · intro u hu'
      simp only at hu'
      split at hu'
      · rename_i h0
        obtain ⟨ah, hah, h0⟩ := (Option.any_eq_true _ _).1 h0
        have := ha.2 _ hah
        simp only [decide_eq_true_eq] at h0
        cases hu'
        exact side.2 (by omega)
      · rename_i h0
        cases hah : a.2 <;> cases hbh : b.2 <;> simp only [hah, hbh, Option.either, Option.map_none,
          Option.map_some, reduceCtorEq, Option.some.injEq, Option.any_some, decide_eq_true_eq] at hu' h0
        · have := hb.2 _ hbh; omega
        · have := ha.2 _ hah; omega
        · have := ha.2 _ hah; have := hb.2 _ hbh; omega
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

end Interval

end Stilt
