import Stilt.Library.Regex.Search
import Stilt.Library.Regex.Choices

/-!
# The match that `std.regex` finds is the one that the pattern prefers

`search_first`, for each pattern in which a repeated part takes at least one scalar value
(std.regex-matching). For the others, the paragraph is false: the examples at the end give the
match that the source finds, and the one that the paragraph describes.
-/

namespace Stilt.Library.Regex

variable {P : List Op} {points : List Nat}

variable (P points) in
/-- Trying every way from the address and the position ends, and gives what `k` does. -/
def Leads (pc : Nat) (k : Cont) (i : Nat) : Prop :=
  Halts P points pc i ∧ ∀ s, ways P points pc i s = k i s

theorem Leads.congr {pc : Nat} {k k' : Cont} {i : Nat} (h : Leads P points pc k i)
    (hk : ∀ s, k i s = k' i s) : Leads P points pc k' i := ⟨h.1, fun s => (h.2 s).trans (hk s)⟩

theorem Leads.jump {pc e : Nat} {k : Cont} {i : Nat} (hp : P[pc]? = some (.jump e))
    (h : Leads P points e k i) : Leads P points pc k i := by
  obtain ⟨h1, h2⟩ := ways_jump hp h.1
  exact ⟨h1, fun s => (h2 s).trans (h.2 s)⟩

theorem Leads.choice {pc e : Nat} {k k' : Cont} {i : Nat} {greedy : Bool}
    (hp : P[pc]? = some (Regex.choice (pc + 1) e greedy)) (h : Leads P points (pc + 1) k i)
    (h' : Leads P points e k' i) :
    Leads P points pc (fun i s => if greedy then k i s ++ k' i s else k' i s ++ k i s) i := by
  cases greedy with
  | true =>
    obtain ⟨h1, h2⟩ := ways_split hp h.1 h'.1
    exact ⟨h1, fun s => by rw [h2, h.2, h'.2]; rfl⟩
  | false =>
    obtain ⟨h1, h2⟩ := ways_split hp h'.1 h.1
    exact ⟨h1, fun s => by rw [h2, h.2, h'.2]; rfl⟩

variable (P points) in
/-- The code `c`, of `len` instructions, does what `f` does, wherever the program holds it. -/
def Does (c : Nat → List Op) (len : Nat) (f : Cont → Cont) (null : Bool) : Prop :=
  ∀ b, Here P b (c b) → ∀ i k, (∀ j, Next points null i j → Leads P points (b + len) k j) →
    Leads P points b (f k) i

section
variable {c : Nat → List Op} {len : Nat} {f : Cont → Cont} {null : Bool}

/-- What follows a repetition: its `if` tells whether it matched nothing. -/
theorem after_repetition {e i : Nat} {k r : Cont}
    (h : ∀ j, i < j → j ≤ points.length → Leads P points e r j)
    (h' : null = true → Leads P points e k i) :
    ∀ j, Next points null i j → Leads P points e (fun j s => if j = i then k j s else r j s) j := by
  intro j hj
  rcases hj with ⟨h1, h2⟩ | ⟨rfl, hn⟩
  · exact (h j h1 h2).congr fun s => by rw [ite_eq_right (by omega)]
  · exact (h' hn).congr fun s => by rw [ite_eq_left rfl]

theorem does_copies (hc : Does P points c len f null) (hl : ∀ b, (c b).length = len) {k rest : Cont} :
    ∀ (n b : Nat), Here P b (copies c len b n) → (null = true → n ≤ 1 ∧ rest = k) →
      ∀ i, (∀ j, Next points (n == 0 || null) i j → Leads P points (b + n * len) rest j) →
        Leads P points b (atLeast f rest k n) i := by
  intro n
  induction n with
  | zero =>
    intro b _ _ i h
    have := h i (.inr ⟨rfl, rfl⟩)
    rwa [Nat.zero_mul] at this
  | succ n ih =>
    intro b hb hn i h
    obtain ⟨h1, h2⟩ := here_append hb
    rw [hl] at h2
    have he : b + (n + 1) * len = b + len + n * len := by rw [Nat.succ_mul]; omega
    rw [he] at h
    refine hc b h1 i _ (after_repetition (fun j hj hj' => ?_) fun hnull => ?_)
    · refine ih (b + len) h2 (fun hnull => ⟨by have := (hn hnull).1; omega, (hn hnull).2⟩) j
        fun l hl => h l ?_
      rcases hl with hl | ⟨rfl, -⟩
      · exact .inl (by omega)
      · exact .inl ⟨hj, hj'⟩
    · obtain ⟨h3, rfl⟩ := hn hnull
      have := h i (.inr ⟨rfl, by rw [hnull]; simp⟩)
      rwa [show n = 0 by omega, Nat.zero_mul] at this

theorem does_forks (hc : Does P points c len f null) (hl : ∀ b, (c b).length = len) {k : Cont}
    {e : Nat} {greedy : Bool} :
    ∀ (n b : Nat), Here P b (forks c len e greedy b n) → b + n * (len + 1) = e →
      (null = true → n ≤ 1) → ∀ i, (∀ j, Next points true i j → Leads P points e k j) →
        Leads P points b (atMost f greedy k n) i := by
  intro n
  induction n with
  | zero =>
    intro b _ he _ i h
    rw [Nat.zero_mul] at he
    subst he
    exact h i (.inr ⟨rfl, rfl⟩)
  | succ n ih =>
    intro b hb he hn i h
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [hl] at h3
    have he' : b + 1 + len + n * (len + 1) = e := by rw [Nat.succ_mul] at he; omega
    refine .choice h1 (hc (b + 1) h2 i _ (after_repetition (fun j hj hj' => ?_) fun hnull => ?_))
      (h i (.inr ⟨rfl, rfl⟩))
    · refine ih _ h3 he' (fun hnull => by have := hn hnull; omega) j fun l hl => h l ?_
      rcases hl with hl | ⟨rfl, -⟩
      · exact .inl (by omega)
      · exact .inl ⟨hj, hj'⟩
    · have := hn hnull
      obtain rfl : n = 0 := by omega
      rw [Nat.zero_mul] at he'
      rw [show b + 1 + len = e by omega]
      exact h i (.inr ⟨rfl, rfl⟩)

theorem does_loop (hc : Does P points c len f false) {k : Cont} {top : Nat} {greedy : Bool}
    (h1 : P[top]? = some (choice (top + 1) (top + (len + 2)) greedy))
    (h2 : Here P (top + 1) (c (top + 1))) (h3 : P[top + 1 + len]? = some (.jump top)) :
    ∀ n i, points.length - i < n →
      (∀ j, Next points true i j → Leads P points (top + (len + 2)) k j) →
        Leads P points top (atMost f greedy k n) i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hn h
    refine .choice h1 (hc _ h2 i _ (after_repetition (fun j hj hj' => ?_) fun h => by cases h))
      (h i (.inr ⟨rfl, rfl⟩))
    refine .jump h3 (ih j (by omega) fun l hl => h l ?_)
    rcases hl with hl | ⟨rfl, -⟩
    · exact .inl (by omega)
    · exact .inl ⟨hj, hj'⟩

end

mutual

theorem does_code : ∀ (n : Node), plain n = true →
    Does P points (code n) (count n) (choices points n) (nullable n)
  | .empty, _ => fun b _ i k h => h i (.inr ⟨rfl, rfl⟩)
  | .chars rs, _ => fun b hb i k h => by
    have hp := (here_cons hb).1
    have hl : hit points rs i = true → i < points.length := fun hh => by
      rcases Nat.lt_or_ge i points.length with hl | hl
      · exact hl
      · unfold hit at hh
        rw [List.getElem?_eq_none hl] at hh; cases hh
    have hn := fun hh : hit points rs i = true => h (i + 1) (.inl ⟨by omega, by have := hl hh; omega⟩)
    obtain ⟨h1, h2⟩ := ways_cls hp fun hh => (hn hh).1
    refine ⟨h1, fun s => ?_⟩
    rw [h2, choices]
    dsimp only
    by_cases hh : hit points rs i = true
    · rw [ite_eq_left hh, ite_eq_left hh]; exact (hn hh).2 s
    · rw [ite_eq_right hh, ite_eq_right hh]
  | .test w, _ => fun b hb i k h => by
    have hn := h i (.inr ⟨rfl, rfl⟩)
    obtain ⟨h1, h2⟩ := ways_assert (here_cons hb).1 fun _ => hn.1
    refine ⟨h1, fun s => ?_⟩
    rw [h2, choices]
    dsimp only
    split
    · exact hn.2 s
    · rfl
  | .seq items, h => fun b hb i k => by
    rw [plain] at h; rw [code] at hb; rw [count, nullable, choices]
    exact does_seq items h b hb i k
  | .either options, h => fun b hb i k => by
    rw [plain] at h; rw [code] at hb; rw [count, nullable, choices]
    exact does_either options h b _ rfl hb i k
  | .group index inner, h => fun b hb i k hk => by
    rw [plain] at h; rw [code] at hb; rw [count] at hk; rw [nullable] at hk
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    have h3 := (here_cons h3).1
    have := does_code inner h (b + 1) h2 i (fun j s => k j (s.set (2 * index + 1) (some j)))
      fun j hj => by
        have hk := hk j hj
        rw [show b + (count inner + 2) = b + 1 + count inner + 1 by omega] at hk
        obtain ⟨h4, h5⟩ := ways_save h3 hk.1
        exact ⟨h4, fun s => (h5 s).trans (hk.2 _)⟩
    obtain ⟨h4, h5⟩ := ways_save h1 this.1
    exact ⟨h4, fun s => by rw [h5, this.2, choices]⟩
  | .rep inner min none greedy, h => fun b hb i k hk => by
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [code] at hb; rw [count] at hk; rw [nullable] at hk; rw [choices]
    have hin := does_code inner h.1
    rw [h.2] at hin hk
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_copies (length_code inner)] at h2
    obtain ⟨h2, h3⟩ := here_cons h2
    obtain ⟨h3, h4⟩ := here_append h3
    rw [length_code] at h4
    refine does_copies hin (length_code inner) min b h1 (fun h => by cases h) i fun j hj => ?_
    refine does_loop hin h2 h3 (here_cons h4).1 _ j (by omega) fun l hl => ?_
    rw [Nat.add_assoc]
    refine hk l ?_
    have := hj.trans hl
    rwa [Bool.and_true] at this
  | .rep inner min (some max) greedy, h => fun b hb i k hk => by
    simp only [plain, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rw [code] at hb; rw [count] at hk; rw [nullable] at hk; rw [choices]
    have hin := does_code inner h.1
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_copies (length_code inner)] at h2
    have hnull : nullable inner = true → min ≤ 1 ∧ max ≤ 1 := fun hn => by
      rcases h.2 with h | h
      · rw [hn] at h; cases h
      · exact h
    have hrest : ∀ j, Next points (min == 0 || nullable inner) i j →
        Leads P points (b + min * count inner) (atMost (choices points inner) greedy k (max - min)) j := by
      intro j hj
      refine does_forks hin (length_code inner) _ _ h2 rfl (fun hn => by have := hnull hn; omega) j
        fun l hl => ?_
      rw [Nat.add_assoc]
      refine hk l ?_
      have := hj.trans hl
      rwa [Bool.and_true] at this
    by_cases hz : nullable inner = true ∧ min = 0
    · obtain ⟨-, rfl⟩ := hz
      have := hrest i (.inr ⟨rfl, rfl⟩)
      rwa [Nat.zero_mul] at this
    refine does_copies hin (length_code inner) min b h1 (fun hn => ⟨(hnull hn).1, ?_⟩) i hrest
    have := hnull hn
    have h0 : min ≠ 0 := fun h0 => hz ⟨hn, h0⟩
    rw [show max - min = 0 by omega]; rfl

theorem does_seq : ∀ (ns : List Node), allPlain ns = true →
    Does P points (codeSeq ns) (counts ns) (choicesSeq points ns) (allNullable ns)
  | [], _ => fun b _ i k h => h i (.inr ⟨rfl, rfl⟩)
  | n :: ns, h => fun b hb i k hk => by
    simp only [allPlain, Bool.and_eq_true] at h
    rw [codeSeq] at hb; rw [counts] at hk; rw [allNullable] at hk; rw [choicesSeq]
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_code] at h2
    refine does_code n h.1 b h1 i _ fun j hj => does_seq ns h.2 _ h2 j k fun l hl => ?_
    rw [Nat.add_assoc]; exact hk l (hj.trans hl)

theorem does_either : ∀ (ns : List Node), allPlain ns = true → ∀ (b e : Nat),
    b + countEither ns = e → Here P b (codeEither ns e b) → ∀ i k,
      (∀ j, Next points (anyNullable ns) i j → Leads P points e k j) →
        Leads P points b (choicesEither points ns k) i
  | [], _, b, e, he, _, i, k, h => by
    rw [countEither] at he; subst he; exact h i (.inr ⟨rfl, rfl⟩)
  | [n], hp, b, e, he, hb, i, k, h => by
    simp only [allPlain, Bool.and_true] at hp
    rw [countEither] at he; subst he
    exact does_code n hp b hb i k h
  | n :: o :: ns, hp, b, e, he, hb, i, k, h => by
    rw [allPlain, Bool.and_eq_true] at hp
    rw [countEither] at he; rw [codeEither] at hb
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    obtain ⟨h3, h4⟩ := here_cons h3
    have ha := does_code n hp.1 (b + 1) h2 i k fun j hj =>
      .jump h3 (h j (hj.weak fun hn => by rw [anyNullable, hn]; rfl))
    have hb := does_either (o :: ns) hp.2 (b + count n + 2) e (by omega)
      (by rwa [show b + 1 + count n + 1 = b + count n + 2 by omega] at h4) i k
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
first in the order in which the pattern prefers its choices (std.regex-matching). It holds of
the patterns that repeat only parts that take at least one scalar value.

Missing from std.regex-matching: the match of a pattern that repeats a part which may match
nothing, where the source doesn't always find the one that the paragraph gives, and offsets in
bytes. -/
theorem search_first {n : Node} (hn : plain n = true) {empty : Slots} {start : Nat}
    (hs : start ≤ points.length) : search (program n) points empty start =
      ((List.range' start (points.length + 1 - start)).flatMap (matchesAt points n empty)).head? := by
  have hp : program n = .save 0 :: (code n 1 ++ [.save 1, .done]) := by
    unfold program; rw [emit_eq]; simp
  have hh : Here (program n) 0 (.save 0 :: (code n 1 ++ [.save 1, .done])) := by
    intro m _; rw [hp, Nat.zero_add]
  obtain ⟨h0, h1⟩ := here_cons hh
  obtain ⟨h1, h2⟩ := here_append h1
  rw [length_code] at h2
  obtain ⟨h2, h3⟩ := here_cons h2
  have h3 := (here_cons h3).1
  have hl : ∀ j, Halts (program n) points 0 j ∧
      ∀ s, ways (program n) points 0 j s =
        choices points n (fun e s => [s.set 1 (some e)]) j (s.set 0 (some j)) := by
    intro j
    have := does_code n hn 1 h1 j (fun e s => [s.set 1 (some e)]) fun e _ => by
      obtain ⟨h4, h5⟩ := ways_save (points := points) (i := e) h2 (ways_done (s := []) h3).2
      exact ⟨h4, fun s => (h5 s).trans (ways_done h3).1⟩
    obtain ⟨h4, h5⟩ := ways_save h0 this.1
    exact ⟨h4, fun s => (h5 s).trans (this.2 _)⟩
  rw [search_eq (fun j => (hl j).1) hs]
  congr 1
  exact congrArg List.flatten (List.map_congr_left fun j _ => (hl j).2 empty)

/-! ## Examples

Each gives the slots that the machine finds, then the first of those that the paragraph
prefers. `a*b|a` and `(a|ab)(c|bcd)` are plain. In the others, a repetition may match nothing,
and the machine finds another match or other groups (std.regex-matching). -/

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

#guard plain alternation
#guard found alternation [97, 98, 99] 2 = some [some 0, some 2, some 0, some 1, some 1, some 2]
#guard preferred alternation [97, 98, 99] 2 = found alternation [97, 98, 99] 2

/-- `(|a)*` on `aa` finds the whole text, though the pattern prefers the empty alternative, and
a repetition that matched nothing ends the quantifier. -/
def star : Node := .rep (.group 1 (.either [.empty, a])) 0 none true

#guard !plain star
#guard found star [97, 97] 1 = some [some 0, some 2, some 1, some 2]
#guard preferred star [97, 97] 1 = some [some 0, some 0, some 0, some 0]

/-- `(a??){0,2}$` on `a`. -/
def bounded : Node := .seq [.rep (.group 1 (.rep a 0 (some 1) false)) 0 (some 2) true, .test 1]

#guard found bounded [97] 1 = some [some 0, some 1, some 0, some 1]
#guard preferred bounded [97] 1 = some [some 0, some 1, some 1, some 1]

end Stilt.Library.Regex
