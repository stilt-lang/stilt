import Stilt.Library.Regex.Language
import Stilt.Library.Regex.Compiled
import Stilt.Library.Regex.Size

/-!
# A search finds a match wherever there is one

`search_isSome`: the choices that a pattern prefers lose none of the parts of the text that it
matches, though a repetition that matched nothing ends its quantifier. Leaving that repetition
out gives the same part of the text.
-/

namespace Stilt.Library.Regex

variable {points : List Nat}

/-- Whether `k` gives a match doesn't depend on what the groups hold. -/
def Uniform (k : Cont) : Prop := ∀ j s s', k j s ≠ [] → k j s' ≠ []

def Alive (k : Cont) (j : Nat) : Prop := ∃ s, k j s ≠ []

/-- `f` gives a match from where it starts just when `R` leads to where `k` gives one. -/
def Reaches (f : Cont → Cont) (R : Nat → Nat → Prop) : Prop :=
  ∀ k, Uniform k → ∀ i s, f k i s ≠ [] ↔ ∃ e, R i e ∧ Alive k e

section
variable {f : Cont → Cont} {R : Nat → Nat → Prop} {k rest : Cont}

theorem Reaches.uniform (h : Reaches f R) (hk : Uniform k) : Uniform (f k) :=
  fun j s s' hn => (h k hk j s').2 ((h k hk j s).1 hn)

theorem oneMore_reaches (hf : Reaches f R) (hk : Uniform k) (hr : Uniform rest) (i : Nat) (s : Slots) :
    oneMore f k rest i s ≠ [] ↔ ∃ m, R i m ∧ (m = i ∧ Alive k i ∨ m ≠ i ∧ Alive rest m) := by
  have hu : Uniform fun j s => if j = i then k j s else rest j s := by
    intro j s s' h
    dsimp only at h ⊢
    split at h
    · rename_i hj; rw [ite_eq_left hj]; exact hk j s s' h
    · rename_i hj; rw [ite_eq_right hj]; exact hr j s s' h
  refine (hf _ hu i s).trans ⟨?_, ?_⟩
  · rintro ⟨m, h1, s', h2⟩
    refine ⟨m, h1, ?_⟩
    dsimp only at h2
    split at h2
    · rename_i hj; subst hj; exact .inl ⟨rfl, s', h2⟩
    · rename_i hj; exact .inr ⟨hj, s', h2⟩
  · rintro ⟨m, h1, ⟨rfl, s', h2⟩ | ⟨hj, s', h2⟩⟩
    · exact ⟨m, h1, s', by dsimp only; rw [ite_eq_left rfl]; exact h2⟩
    · exact ⟨m, h1, s', by dsimp only; rw [ite_eq_right hj]; exact h2⟩

/-- Up to `n` repetitions, or any number of them where the text has fewer than `n` scalar values
left. -/
theorem atMost_reaches (hf : Reaches f R) (hk : Uniform k) (hR : Forward points R) (greedy : Bool) :
    ∀ n, Uniform (atMost f greedy k n) ∧ ∀ i s,
      (atMost f greedy k n i s ≠ [] → ∃ r e, r ≤ n ∧ Power R r i e ∧ Alive k e) ∧
      ∀ r e, r ≤ n ∨ points.length - i < n → Power R r i e → Alive k e →
        atMost f greedy k n i s ≠ [] := by
  intro n
  suffices H : ∀ i s, _ from ⟨fun j s s' h => by
    obtain ⟨r, e, h1, h2, h3⟩ := (H j s).1 h
    exact (H j s').2 r e (.inl h1) h2 h3, H⟩
  induction n with
  | zero =>
    refine fun i s => ⟨fun h => ⟨0, i, Nat.le_refl _, rfl, s, h⟩, fun r e h h1 h2 => ?_⟩
    obtain rfl : r = 0 := by omega
    cases h1
    obtain ⟨s', h2⟩ := h2
    exact hk i s' s h2
  | succ n ih =>
    have hr : Uniform (atMost f greedy k n) := fun j s s' h => by
      obtain ⟨r, e, h1, h2, h3⟩ := (ih j s).1 h
      exact (ih j s').2 r e (.inl h1) h2 h3
    intro i s
    have hs : atMost f greedy k (n + 1) i s ≠ [] ↔
        oneMore f k (atMost f greedy k n) i s ≠ [] ∨ k i s ≠ [] := by
      show (if greedy then _ ++ _ else _ ++ _) ≠ [] ↔ _
      split <;> rw [Ne, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
      exact Or.comm
    rw [hs, oneMore_reaches hf hk hr]
    constructor
    · rintro (⟨m, h1, ⟨rfl, h2⟩ | ⟨-, s', h2⟩⟩ | h)
      · exact ⟨0, m, Nat.zero_le _, rfl, h2⟩
      · obtain ⟨r, e, h3, h4, h5⟩ := (ih m s').1 h2
        exact ⟨r + 1, e, by omega, ⟨m, h1, h4⟩, h5⟩
      · exact ⟨0, i, Nat.zero_le _, rfl, s, h⟩
    · intro r
      induction r with
      | zero => intro e _ h1 ⟨s', h2⟩; cases h1; exact .inr (hk i s' s h2)
      | succ r ihr =>
        rintro e h ⟨m, h1, h2⟩ h3
        by_cases hm : m = i
        · subst hm; exact ihr e (by omega) h2 h3
        · have := hR i m h1
          exact .inl ⟨m, h1, .inr ⟨hm, s, (ih m s).2 r e (by omega) h2 h3⟩⟩

theorem atLeast_reaches (hf : Reaches f R) (hk : Uniform k) {n : Nat} (hu : Uniform rest)
    (h1 : ∀ i s, rest i s ≠ [] → ∃ r e, r ≤ n ∧ Power R r i e ∧ Alive k e)
    (h2 : ∀ i s r e, r ≤ n ∨ points.length < n → Power R r i e → Alive k e → rest i s ≠ []) :
    ∀ (min i : Nat) (s : Slots),
      (atLeast f rest k min i s ≠ [] → ∃ r e, min ≤ r ∧ r ≤ min + n ∧ Power R r i e ∧ Alive k e) ∧
      ∀ r e, min ≤ r → r ≤ min + n ∨ points.length < n → Power R r i e → Alive k e →
        atLeast f rest k min i s ≠ []
  | 0, i, s => by
    refine ⟨fun h => ?_, fun r e _ h => h2 i s r e (by omega)⟩
    obtain ⟨r, e, h3, h4⟩ := h1 i s h
    exact ⟨r, e, Nat.zero_le _, by omega, h4⟩
  | 1, i, s => by
    show (oneMore f k rest i s ≠ [] → _) ∧ ∀ r e, _ → _ → _ → _ → oneMore f k rest i s ≠ []
    rw [oneMore_reaches hf hk hu]
    constructor
    · rintro ⟨m, h3, ⟨rfl, h4⟩ | ⟨-, s', h4⟩⟩
      · exact ⟨1, m, Nat.le_refl _, by omega, ⟨m, h3, rfl⟩, h4⟩
      · obtain ⟨r, e, h5, h6, h7⟩ := h1 m s' h4
        exact ⟨r + 1, e, by omega, by omega, ⟨m, h3, h6⟩, h7⟩
    · intro r
      induction r with
      | zero => intro e h; omega
      | succ r ih =>
        rintro e - h ⟨m, h3, h4⟩ h5
        by_cases hm : m = i
        · subst hm
          cases r with
          | zero => cases h4; exact ⟨_, h3, .inl ⟨rfl, h5⟩⟩
          | succ r => exact ih e (by omega) (by omega) h4 h5
        · exact ⟨m, h3, .inr ⟨hm, s, h2 m s r e (by omega) h4 h5⟩⟩
  | min + 2, i, s => by
    have ih := atLeast_reaches hf hk hu h1 h2 (min + 1)
    have hu' : Uniform (atLeast f rest k (min + 1)) := fun j s s' h => by
      obtain ⟨r, e, h3, h4, h5, h6⟩ := (ih j s).1 h
      exact (ih j s').2 r e h3 (.inl h4) h5 h6
    show (f _ i s ≠ [] → _) ∧ ∀ r e, _ → _ → _ → _ → f _ i s ≠ []
    rw [hf _ hu' i s]
    constructor
    · rintro ⟨m, h3, s', h4⟩
      obtain ⟨r, e, h5, h6, h7, h8⟩ := (ih m s').1 h4
      exact ⟨r + 1, e, by omega, by omega, ⟨m, h3, h7⟩, h8⟩
    · rintro r e hr h h3 h4
      obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      obtain ⟨m, h5, h6⟩ := h3
      exact ⟨m, h5, s, (ih m s).2 r e (by omega) (by omega) h6 h4⟩

/-- A quantifier with up to `n` repetitions beyond its lower bound, where `S` holds of the numbers
of repetitions that it allows, and of more only where the text has fewer than `n` scalar
values. -/
theorem rep_reaches (hf : Reaches f R) (hR : Forward points R) (greedy : Bool) {min n : Nat}
    {S : Nat → Prop} (hS : ∀ r, min ≤ r → r ≤ min + n → S r)
    (hS' : ∀ r, S r → min ≤ r ∧ (r ≤ min + n ∨ points.length < n)) :
    Reaches (fun k => atLeast f (atMost f greedy k n) k min) fun i e => ∃ r, S r ∧ Power R r i e := by
  intro k hk i s
  obtain ⟨hu, h⟩ := atMost_reaches hf hk hR greedy n
  have := atLeast_reaches (points := points) (n := n) hf hk hu (fun i s => (h i s).1)
    (fun i s r e hr => (h i s).2 r e (by omega)) min i s
  constructor
  · intro hn
    obtain ⟨r, e, h1, h2, h3, h4⟩ := this.1 hn
    exact ⟨e, ⟨r, hS r h1 h2, h3⟩, h4⟩
  · rintro ⟨e, ⟨r, h1, h3⟩, h4⟩
    exact this.2 r e (hS' r h1).1 (hS' r h1).2 h3 h4

theorem Reaches.congr {R' : Nat → Nat → Prop} (h : Reaches f R) (hr : ∀ i e, R i e ↔ R' i e) :
    Reaches f R' := fun k hk i s => by simp only [h k hk i s, hr]

end

mutual

theorem choices_reaches : ∀ (n : Node), inBounds n = true →
    Reaches (choices points n) (Lang points n)
  | .empty, _ => fun k hk i s => by
    simp only [choices, Lang]
    exact ⟨fun h => ⟨i, rfl, s, h⟩, fun ⟨e, h, s', h'⟩ => by cases h; exact hk i s' s h'⟩
  | .chars rs, _ => fun k hk i s => by
    simp only [choices, Lang]
    constructor
    · intro h
      split at h
      · rename_i hh; exact ⟨i + 1, ⟨hh, rfl⟩, s, h⟩
      · exact absurd rfl h
    · rintro ⟨e, ⟨h, rfl⟩, s', h'⟩
      rw [ite_eq_left h]; exact hk _ s' s h'
  | .test w, _ => fun k hk i s => by
    simp only [choices, Lang]
    constructor
    · intro h
      split at h
      · rename_i hh; exact ⟨i, ⟨hh, rfl⟩, s, h⟩
      · exact absurd rfl h
    · rintro ⟨e, ⟨h, rfl⟩, s', h'⟩
      rw [ite_eq_left h]; exact hk _ s' s h'
  | .seq items, h => fun k hk i s => by
    rw [inBounds] at h
    simp only [choices, Lang]
    exact choicesSeq_reaches items h k hk i s
  | .either options, h => fun k hk i s => by
    rw [inBounds] at h
    simp only [choices, Lang]
    exact choicesEither_reaches options h k hk i s
  | .group index inner, h => fun k hk i s => by
    rw [inBounds] at h
    simp only [choices, Lang]
    rw [choices_reaches inner h _ (fun j s s' h => hk j _ _ h) i _]
    constructor
    · rintro ⟨e, h1, s', h2⟩; exact ⟨e, h1, _, h2⟩
    · rintro ⟨e, h1, s', h2⟩; exact ⟨e, h1, s', hk e s' _ h2⟩
  | .rep inner min none greedy, h => fun k hk i s => by
    simp only [inBounds, Bool.and_eq_true] at h
    simp only [choices]
    refine ((rep_reaches (choices_reaches inner h.1) (lang_forward inner) greedy
      (S := fun r => min ≤ r) (fun _ h _ => h)
      fun r h => ⟨h, .inr (by omega)⟩).congr fun i e => ?_) k hk i s
    simp only [Lang]
  | .rep inner min (some max) greedy, h => fun k hk i s => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [choices]
    refine ((rep_reaches (choices_reaches inner h.1.1) (lang_forward inner) greedy
      (S := fun r => min ≤ r ∧ r ≤ max) (fun r h1 h2 => ⟨h1, by omega⟩)
      fun r h => ⟨h.1, .inl (by omega)⟩).congr fun i e => ?_) k hk i s
    simp only [Lang, and_assoc]

theorem choicesSeq_reaches : ∀ (ns : List Node), allInBounds ns = true →
    Reaches (choicesSeq points ns) (LangSeq points ns)
  | [], _ => fun k hk i s => by
    simp only [choicesSeq, LangSeq]
    exact ⟨fun h => ⟨i, rfl, s, h⟩, fun ⟨e, h, s', h'⟩ => by cases h; exact hk i s' s h'⟩
  | n :: ns, h => fun k hk i s => by
    simp only [allInBounds, Bool.and_eq_true] at h
    have hs := choicesSeq_reaches ns h.2
    simp only [choicesSeq, LangSeq]
    rw [choices_reaches n h.1 _ (hs.uniform hk) i s]
    constructor
    · rintro ⟨m, h1, s', h2⟩
      obtain ⟨e, h3, h4⟩ := (hs k hk m s').1 h2
      exact ⟨e, ⟨m, h1, h3⟩, h4⟩
    · rintro ⟨e, ⟨m, h1, h3⟩, h4⟩
      exact ⟨m, h1, s, (hs k hk m s).2 ⟨e, h3, h4⟩⟩

theorem choicesEither_reaches : ∀ (ns : List Node), allInBounds ns = true →
    Reaches (choicesEither points ns) (LangEither points ns)
  | [], _ => fun k hk i s => by
    simp only [choicesEither, LangEither]
    exact ⟨fun h => ⟨i, rfl, s, h⟩, fun ⟨e, h, s', h'⟩ => by cases h; exact hk i s' s h'⟩
  | [n], h => fun k hk i s => by
    simp only [allInBounds, Bool.and_true] at h
    simp only [choicesEither, LangEither]
    exact choices_reaches n h k hk i s
  | n :: o :: ns, h => fun k hk i s => by
    rw [allInBounds, Bool.and_eq_true] at h
    simp only [choicesEither, LangEither]
    rw [Ne, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    have h1 := choices_reaches n h.1 k hk i s
    have h2 := choicesEither_reaches (o :: ns) h.2 k hk i s
    constructor
    · rintro (h | h)
      · obtain ⟨e, h3, h4⟩ := h1.1 h; exact ⟨e, .inl h3, h4⟩
      · obtain ⟨e, h3, h4⟩ := h2.1 h; exact ⟨e, .inr h3, h4⟩
    · rintro ⟨e, h3 | h3, h4⟩
      · exact .inl (h1.2 ⟨e, h3, h4⟩)
      · exact .inr (h2.2 ⟨e, h3, h4⟩)

end

/-- A search finds a match exactly when some part of the text from its start on is one that
the pattern matches, whatever the pattern repeats (std.regex-matching). -/
theorem search_isSome {n : Node} (hn : inBounds n = true) {empty : Slots} {start : Nat}
    (hs : start ≤ points.length) : (search (program n) points empty start).isSome = true ↔
      ∃ j e, start ≤ j ∧ j ≤ points.length ∧ Lang points n j e := by
  rw [search_first n hs, Option.isSome_iff_ne_none, Ne, List.head?_eq_none_iff,
    List.flatMap_eq_nil_iff]
  have key : ∀ j, matchesAt points n empty j ≠ [] ↔ ∃ e, Lang points n j e := fun j => by
    unfold matchesAt
    rw [choices_reaches n hn _ (fun _ _ _ _ => List.cons_ne_nil _ _) j _]
    exact ⟨fun ⟨e, h, _⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨e, h, [], List.cons_ne_nil _ _⟩⟩
  constructor
  · intro h
    refine Classical.byContradiction fun hc => h fun j hj => Classical.byContradiction fun hj' => ?_
    obtain ⟨e, he⟩ := (key j).1 hj'
    rw [List.mem_range'_1] at hj
    exact hc ⟨j, e, by omega, by omega, he⟩
  · rintro ⟨j, e, h1, h2, h3⟩ h
    exact (key j).2 ⟨e, h3⟩ (h j (List.mem_range'_1.2 (by omega)))

end Stilt.Library.Regex
