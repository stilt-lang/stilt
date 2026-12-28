import Stilt.Library.Regex.Quantifiers
import Stilt.Library.Regex.Nesting

/-!
# The match that `std.regex` finds is the one that the pattern prefers

`search_first`, for every pattern (std.regex-matching).
-/

namespace Stilt.Library.Regex

variable {P : List Op} {L : Nat} {points : List Nat}

/-- A quantifier that holds no marks, by the test of the source. -/
theorem marks_false {inner : Node} {min : Nat} {max : Option Nat} (h : marks inner min max = false)
    (hn : nullable inner = true) : max = some min ∨ max = some 1 := by
  unfold marks at h
  rw [hn, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
    Decidable.not_not, Decidable.not_not] at h
  exact h

mutual

theorem does_code : ∀ (n : Node),
    Does P L points (code n) (count n) (choices points n) (nullable n) (nest n)
  | .empty => fun b _ i d k _ h => by
    have := h i (.inr ⟨rfl, rfl⟩)
    rwa [near_self] at this
  | .chars rs => fun b hb i d k hd h => by
    have hp := (here_cons hb).1
    have hl : hit points rs i = true → i < points.length := fun hh => by
      rcases Nat.lt_or_ge i points.length with hl | hl
      · exact hl
      · unfold hit at hh
        rw [List.getElem?_eq_none hl] at hh; cases hh
    have hn : hit points rs i = true → Leads P L points (b + 1) 0 k (i + 1) := fun hh => by
      have := h (i + 1) (.inl ⟨by omega, by have := hl hh; omega⟩)
      rwa [near_lt d (by omega)] at this
    obtain ⟨h1, h2⟩ := ways_cls hp (Nat.lt_of_le_of_lt (Nat.le_add_right d _) hd) fun hh => (hn hh).1
    refine ⟨h1, fun s => ?_⟩
    rw [h2, choices]
    dsimp only
    by_cases hh : hit points rs i = true
    · rw [ite_eq_left hh, ite_eq_left hh]; exact (hn hh).2 s
    · rw [ite_eq_right hh, ite_eq_right hh]
  | .test w => fun b hb i d k hd h => by
    have hn := h i (.inr ⟨rfl, rfl⟩)
    rw [near_self] at hn
    obtain ⟨h1, h2⟩ := ways_assert (here_cons hb).1 (by omega) fun _ => hn.1
    refine ⟨h1, fun s => ?_⟩
    rw [h2, choices]
    dsimp only
    split
    · exact hn.2 s
    · rfl
  | .seq items => fun b hb i d k => by
    rw [code] at hb; rw [count, nullable, choices, nest]
    exact does_seq items b hb i d k
  | .either options => fun b hb i d k => by
    rw [code] at hb; rw [count, nullable, choices, nest]
    exact does_either options b _ rfl hb i d k
  | .group index inner => fun b hb i d k hd hk => by
    rw [code] at hb; rw [count] at hk; rw [nullable] at hk; rw [nest] at hd
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    have h3 := (here_cons h3).1
    have := does_code inner (b + 1) h2 i d (fun j s => k j (s.set (2 * index + 1) (some j))) hd
      fun j hj => by
        have hk := hk j hj
        rw [show b + (count inner + 2) = b + 1 + count inner + 1 by omega] at hk
        obtain ⟨h4, h5⟩ := ways_save h3 hk.1
        exact ⟨h4, fun s => (h5 s).trans (hk.2 _)⟩
    obtain ⟨h4, h5⟩ := ways_save h1 this.1
    exact ⟨h4, fun s => by rw [h5, this.2, choices]⟩
  | .rep inner min max greedy => fun b hb i d k hd hk => by
    rw [code] at hb; rw [count] at hk; rw [nullable] at hk; rw [nest] at hd
    have he : choices points (.rep inner min max greedy) k = atLeast (choices points inner)
        (atMost (choices points inner) greedy k (beyond points min max)) k min := by
      cases max <;> rw [choices] <;> rfl
    rw [he]
    by_cases h0 : min = 0 ∧ max = some 0
    · obtain ⟨rfl, rfl⟩ := h0
      have := hk i (.inr ⟨rfl, rfl⟩)
      rwa [near_self, show countRep _ _ 0 (some 0) = 0 by simp [countRep, required]] at this
    · rw [ite_eq_right h0] at hd
      exact does_rep (does_code inner) (length_code inner) marks_false b hb i d k hd hk

theorem does_seq : ∀ (ns : List Node),
    Does P L points (codeSeq ns) (counts ns) (choicesSeq points ns) (allNullable ns) (nests ns)
  | [] => fun b _ i d k _ h => by
    have := h i (.inr ⟨rfl, rfl⟩)
    rwa [near_self] at this
  | n :: ns => fun b hb i d k hd hk => by
    rw [codeSeq] at hb; rw [counts] at hk; rw [allNullable] at hk; rw [choicesSeq]
    rw [nests] at hd
    have hm := Nat.le_max_left (nest n) (nests ns)
    have hm' := Nat.le_max_right (nest n) (nests ns)
    have hd : d + max (nest n) (nests ns) < L := hd
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_code] at h2
    refine does_code n b h1 i d _ (by omega) fun j hj => ?_
    have hle := near_le i d j
    refine does_seq ns _ h2 j _ k (by omega) fun l hl => ?_
    rw [near_near d hj.le hl.le, Nat.add_assoc]; exact hk l (hj.trans hl)

theorem does_either : ∀ (ns : List Node) (b e : Nat),
    b + countEither ns = e → Here P b (codeEither ns e b) → ∀ i d k, d + nests ns < L →
      (∀ j, Next points (anyNullable ns) i j → Leads P L points e (near i d j) k j) →
        Leads P L points b d (choicesEither points ns k) i
  | [], b, e, he, _, i, d, k, _, h => by
    rw [countEither] at he; subst he
    have := h i (.inr ⟨rfl, rfl⟩)
    rwa [near_self] at this
  | [n], b, e, he, hb, i, d, k, hd, h => by
    rw [countEither] at he; subst he
    rw [nests] at hd
    have hm := Nat.le_max_left (nest n) (nests [])
    have hd : d + max (nest n) (nests []) < L := hd
    exact does_code n b hb i d k (by omega) h
  | n :: o :: ns, b, e, he, hb, i, d, k, hd, h => by
    rw [countEither] at he; rw [codeEither] at hb
    rw [nests] at hd
    have hm := Nat.le_max_left (nest n) (nests (o :: ns))
    have hm' := Nat.le_max_right (nest n) (nests (o :: ns))
    have hd : d + max (nest n) (nests (o :: ns)) < L := hd
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    obtain ⟨h3, h4⟩ := here_cons h3
    have ha := does_code n (b + 1) h2 i d k (by omega) fun j hj =>
      .jump h3 (h j (hj.weak fun hn => by rw [anyNullable, hn]; rfl))
    have hb := does_either (o :: ns) (b + count n + 2) e (by omega)
      (by rwa [show b + 1 + count n + 1 = b + count n + 2 by omega] at h4) i d k (by omega)
      fun j hj => h j (hj.weak fun hn => by rw [anyNullable, hn, Bool.or_true])
    obtain ⟨h5, h6⟩ := ways_split h1 ha.1 hb.1
    exact ⟨h5, fun s => by rw [h6, ha.2, hb.2, choicesEither]⟩

end

/-! ## The match that is found -/

/-- The program that `compile` makes of a parsed pattern. -/
def program (n : Node) : List Op := emit n [.save 0] ++ [.save 1] ++ [.done]

/-- The matches that start at `j`, in the order that the pattern prefers them, each with its
start and its end in the first two slots. -/
def matchesAt (points : List Nat) (n : Node) (empty : Slots) (j : Nat) : List Slots :=
  choices points n (fun e s => [s.set 1 (some e)]) j (empty.set 0 (some j))

/-- Of the matches that start at the leftmost position where any starts, `search` finds the
first in the order in which the pattern prefers its choices, whatever the pattern repeats
(std.regex-matching).

Missing from std.regex-matching: offsets in bytes. -/
theorem search_first (n : Node) {empty : Slots} {start : Nat} (hs : start ≤ points.length) :
    search (program n) points empty start =
      ((List.range' start (points.length + 1 - start)).flatMap (matchesAt points n empty)).head? := by
  have hp : program n = .save 0 :: (code n 1 ++ [.save 1, .done]) := by
    unfold program; rw [emit_eq]; simp
  have hh : Here (program n) 0 (.save 0 :: (code n 1 ++ [.save 1, .done])) := by
    intro m _; rw [hp, Nat.zero_add]
  have hn : nest n ≤ nesting (program n) := by
    rw [hp]
    exact nest_le (fun _ => rfl) (.cons (fun _ => rfl) (.one fun _ => rfl))
  obtain ⟨h0, h1⟩ := here_cons hh
  obtain ⟨h1, h2⟩ := here_append h1
  rw [length_code] at h2
  obtain ⟨h2, h3⟩ := here_cons h2
  have h3 := (here_cons h3).1
  have hl : ∀ j, Halts (program n) (nesting (program n) + 1) points 0 0 j ∧
      ∀ s, ways (program n) (nesting (program n) + 1) points 0 0 j s =
        choices points n (fun e s => [s.set 1 (some e)]) j (s.set 0 (some j)) := by
    intro j
    have := does_code (L := nesting (program n) + 1) n 1 h1 j 0 (fun e s => [s.set 1 (some e)])
      (by omega) fun e _ => by
        have hd := near_le j 0 e
        obtain ⟨h4, h5⟩ := ways_save (L := nesting (program n) + 1) (points := points)
          (d := near j 0 e) (i := e) h2 (ways_done (s := []) (by omega) h3).2
        exact ⟨h4, fun s => (h5 s).trans (ways_done (d := near j 0 e) (by omega) h3).1⟩
    obtain ⟨h4, h5⟩ := ways_save h0 this.1
    exact ⟨h4, fun s => (h5 s).trans (this.2 _)⟩
  rw [search_eq (fun j => (hl j).1) hs]
  congr 1
  exact congrArg List.flatten (List.map_congr_left fun j _ => (hl j).2 empty)

/-! ## Examples

Each gives the slots that the machine finds, which are the first of those that the paragraph
prefers. In all but the first, a repetition may match nothing. -/

def found (n : Node) (text : List Nat) (groups : Nat) : Option Slots :=
  search (program n) text (List.replicate (2 * groups + 2) none) 0

def preferred (n : Node) (text : List Nat) (groups : Nat) : Option Slots :=
  ((List.range' 0 (text.length + 1)).flatMap
    (matchesAt text n (List.replicate (2 * groups + 2) none))).head?

def a : Node := .chars [(97, 97)]
def b : Node := .chars [(98, 98)]
def c : Node := .chars [(99, 99)]

/-- `(a|ab)(c|b)` on `abc`. -/
def alternation : Node := .seq [.group 1 (.either [a, .seq [a, b]]), .group 2 (.either [c, b])]

#guard found alternation [97, 98, 99] 2 = some [some 0, some 2, some 0, some 1, some 1, some 2]
#guard preferred alternation [97, 98, 99] 2 = found alternation [97, 98, 99] 2

/-- `(|a)*` on `aa` matches nothing, since the pattern prefers the empty alternative, and a
repetition that matched nothing ends the quantifier. -/
def star : Node := .rep (.group 1 (.either [.empty, a])) 0 none true

#guard found star [97, 97] 1 = some [some 0, some 0, some 0, some 0]
#guard preferred star [97, 97] 1 = found star [97, 97] 1

/-- `(a|b*)*` on `ab`, whose last repetition matches nothing. -/
def last' : Node := .rep (.group 1 (.either [a, .rep b 0 none true])) 0 none true

#guard found last' [97, 98] 1 = some [some 0, some 2, some 2, some 2]
#guard preferred last' [97, 98] 1 = found last' [97, 98] 1

/-- `(a??){0,2}$` on `a`. -/
def bounded : Node := .seq [.rep (.group 1 (.rep a 0 (some 1) false)) 0 (some 2) true, .test 1]

#guard found bounded [97] 1 = some [some 0, some 1, some 1, some 1]
#guard preferred bounded [97] 1 = found bounded [97] 1

/-- `(^|a){2}b` on `ab`, whose first repetition matches nothing, below the lower bound. -/
def below : Node := .seq [.rep (.group 1 (.either [.test 0, a])) 2 (some 2) true, b]

#guard found below [97, 98] 1 = some [some 0, some 2, some 0, some 1]
#guard preferred below [97, 98] 1 = found below [97, 98] 1

end Stilt.Library.Regex
