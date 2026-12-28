import Stilt.Library.Regex.Compiled

/-!
# Every match of a text

`all` of `std.regex`, which `find_all`, `replace` and `split` go through (std.regex-matching).
`all_matches` says that it gives the matches that the paragraph describes: each search starts
where the last match ended, and an empty match that starts there is left out. The source goes
on from the scalar value after an empty match, which gives the same matches.
-/

namespace Stilt.Library.Regex

/-- `slots.get(k) else 0`. -/
def slot (s : Slots) (k : Nat) : Nat := (s[k]?.join).getD 0

/-! ## Where the choices of a pattern end -/

mutual

/-- Whether the groups of a pattern are numbered from 1, as the parser numbers them. -/
def numbered : Node → Bool
  | .empty | .chars _ | .test _ => true
  | .seq items => allNumbered items
  | .either options => allNumbered options
  | .group index inner => decide (1 ≤ index) && numbered inner
  | .rep inner _ _ _ => numbered inner

def allNumbered : List Node → Bool
  | [] => true
  | n :: ns => numbered n && allNumbered ns

end

/-- What a match of `f` from `i` is: one of `k` from where it stops, at `i` or later in the
text, and with the first two slots as they were. -/
def Stops (points : List Nat) (f : Cont → Cont) : Prop :=
  ∀ (k : Cont) (i : Nat) (s r : Slots), r ∈ f k i s →
    ∃ e s', i ≤ e ∧ (e ≤ points.length ∨ e = i) ∧ s'[0]? = s[0]? ∧ s'.length = s.length ∧ r ∈ k e s'

variable {points : List Nat}

theorem Stops.trans {f g : Cont → Cont} (hf : Stops points f) (hg : Stops points g) :
    Stops points fun k => f (g k) := by
  intro k i s r hr
  obtain ⟨e, s1, h1, h2, h3, h4, hr⟩ := hf _ i s r hr
  obtain ⟨e', s2, h5, h6, h7, h8, hr⟩ := hg _ e s1 r hr
  exact ⟨e', s2, by omega, by omega, h7.trans h3, h8.trans h4, hr⟩

theorem Stops.self : Stops points fun k => k := fun _ i s _ hr =>
  ⟨i, s, Nat.le_refl _, .inr rfl, rfl, rfl, hr⟩

/-- One repetition, and then the rest, or what follows the quantifier. -/
theorem Stops.one {f g : Cont → Cont} (hf : Stops points f) (hg : Stops points g) :
    Stops points fun k i s => f (fun j s => if j = i then k j s else g k j s) i s := by
  intro k i s r hr
  obtain ⟨e, s1, h1, h2, h3, h4, hr⟩ := hf _ i s r hr
  split at hr
  · exact ⟨e, s1, h1, h2, h3, h4, hr⟩
  · obtain ⟨e', s2, h5, h6, h7, h8, hr⟩ := hg _ e s1 r hr
    exact ⟨e', s2, by omega, by omega, h7.trans h3, h8.trans h4, hr⟩

theorem stops_atMost {f : Cont → Cont} (hf : Stops points f) (greedy : Bool) (n : Nat) :
    Stops points fun k => atMost f greedy k n := by
  induction n with
  | zero => exact .self
  | succ n ih =>
    intro k i s r hr
    have hr : r ∈ f (fun j s => if j = i then k j s else atMost f greedy k n j s) i s ++ k i s := by
      unfold atMost at hr
      dsimp only at hr
      split at hr
      · exact hr
      · exact List.mem_append.2 (List.mem_append.1 hr).symm
    rcases List.mem_append.1 hr with hr | hr
    · exact hf.one ih k i s r hr
    · exact Stops.self k i s r hr

theorem stops_atLeast {f g : Cont → Cont} (hf : Stops points f) (hg : Stops points g) (n : Nat) :
    Stops points fun k => atLeast f (g k) k n := by
  induction n with
  | zero => exact hg
  | succ n ih => exact fun k i s r hr => hf.one ih k i s r hr

mutual

theorem choices_stops : ∀ (n : Node), numbered n = true → Stops points (choices points n)
  | .empty, _ => .self
  | .chars rs, _ => fun k i s r hr => by
    rw [choices] at hr
    dsimp only at hr
    split at hr
    · rename_i h
      have : i < points.length := by
        rcases Nat.lt_or_ge i points.length with hl | hl
        · exact hl
        · unfold hit at h; rw [List.getElem?_eq_none hl] at h; cases h
      exact ⟨i + 1, s, by omega, .inl (by omega), rfl, rfl, hr⟩
    · cases hr
  | .test w, _ => fun k i s r hr => by
    rw [choices] at hr
    dsimp only at hr
    split at hr
    · exact ⟨i, s, Nat.le_refl _, .inr rfl, rfl, rfl, hr⟩
    · cases hr
  | .seq items, h => by
    rw [numbered] at h
    exact fun k i s r hr => choicesSeq_stops items h k i s r (by rwa [choices] at hr)
  | .either options, h => by
    rw [numbered] at h
    exact fun k i s r hr => choicesEither_stops options h k i s r (by rwa [choices] at hr)
  | .group index inner, h => fun k i s r hr => by
    simp only [numbered, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [choices] at hr
    obtain ⟨e, s1, h1, h2, h3, h4, hr⟩ := choices_stops inner h.2 _ i _ r hr
    refine ⟨e, _, h1, h2, ?_, ?_, hr⟩
    · rw [List.getElem?_set_ne (by omega), h3, List.getElem?_set_ne (by omega)]
    · rw [List.length_set, h4, List.length_set]
  | .rep inner min none greedy, h => fun k i s r hr => by
    rw [numbered] at h
    rw [choices] at hr
    have hi := choices_stops inner h
    exact stops_atLeast hi (stops_atMost hi greedy _) min k i s r hr
  | .rep inner min (some max) greedy, h => fun k i s r hr => by
    rw [numbered] at h
    rw [choices] at hr
    have hi := choices_stops inner h
    exact stops_atLeast hi (stops_atMost hi greedy _) min k i s r hr

theorem choicesSeq_stops : ∀ (ns : List Node), allNumbered ns = true →
    Stops points (choicesSeq points ns)
  | [], _ => .self
  | n :: ns, h => by
    simp only [allNumbered, Bool.and_eq_true] at h
    exact (choices_stops n h.1).trans (choicesSeq_stops ns h.2)

theorem choicesEither_stops : ∀ (ns : List Node), allNumbered ns = true →
    Stops points (choicesEither points ns)
  | [], _ => .self
  | [n], h => by
    simp only [allNumbered, Bool.and_true] at h
    exact choices_stops n h
  | n :: o :: ns, h => fun k i s r hr => by
    rw [allNumbered, Bool.and_eq_true] at h
    rw [choicesEither] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact choices_stops n h.1 k i s r hr
    · exact choicesEither_stops (o :: ns) h.2 k i s r hr

end

/-- A match starts where it was looked for, and ends there or later in the text. -/
theorem matchesAt_slots {n : Node} (hn : numbered n = true) {empty : Slots} (he : 2 ≤ empty.length)
    {j : Nat} (hj : j ≤ points.length) {s : Slots} (hs : s ∈ matchesAt points n empty j) :
    slot s 0 = j ∧ j ≤ slot s 1 ∧ slot s 1 ≤ points.length := by
  obtain ⟨e, s', h1, h2, h3, h4, hr⟩ := choices_stops n hn _ j _ s hs
  cases List.mem_singleton.1 hr
  rw [List.length_set] at h4
  have h5 : slot (s'.set 1 (some e)) 0 = j := by
    unfold slot
    rw [List.getElem?_set_ne (by omega), h3, List.getElem?_set_self (by omega)]; rfl
  have h6 : slot (s'.set 1 (some e)) 1 = e := by
    unfold slot
    rw [List.getElem?_set_self (by omega)]; rfl
  rw [h5, h6]
  exact ⟨rfl, h1, by omega⟩

/-! ## The loop -/

/-- The loop of `all`, given `search` from a position. -/
def allLoop (first : Nat → Option Slots) (length : Nat) : Nat → Nat → Option Nat → List Slots
  | 0, _, _ => []
  | turns + 1, start, last =>
    if start ≤ length then
      match first start with
      | none => []
      | some s =>
        if slot s 0 = slot s 1 ∧ last = some (slot s 0) then
          allLoop first length turns (slot s 0 + 1) last
        else s :: allLoop first length turns
          (if slot s 1 = slot s 0 then slot s 1 + 1 else slot s 1) (some (slot s 1))
    else []

/-- The matches that `find_all` gives from `start` on, after a match that ended at `last`. -/
inductive Matches (first : Nat → Option Slots) (length : Nat) : Nat → Option Nat → List Slots → Prop
  | stop {start last} : (start ≤ length → first start = none) → Matches first length start last []
  | skip {start last s ms} : start ≤ length → first start = some s → slot s 0 = slot s 1 →
      last = some (slot s 0) → Matches first length (slot s 0 + 1) last ms →
      Matches first length start last ms
  | take {start last s ms} : start ≤ length → first start = some s →
      ¬ (slot s 0 = slot s 1 ∧ last = some (slot s 0)) →
      Matches first length (slot s 1) (some (slot s 1)) ms → Matches first length start last (s :: ms)

/-- What `search` gives lies in the text, and is what a search from each position up to its
start gives. -/
def Leftmost (first : Nat → Option Slots) (length : Nat) : Prop :=
  ∀ start s, start ≤ length → first start = some s → start ≤ slot s 0 ∧ slot s 0 ≤ slot s 1 ∧
    slot s 1 ≤ length ∧ ∀ j, start ≤ j → j ≤ slot s 0 → first j = some s

theorem allLoop_matches {first : Nat → Option Slots} {length : Nat} (h : Leftmost first length) :
    ∀ (turns start : Nat) (last : Option Nat), length + 1 - start < turns →
      Matches first length start last (allLoop first length turns start last) := by
  intro turns
  induction turns with
  | zero => intro start last hl; omega
  | succ turns ih =>
    intro start last hl
    unfold allLoop
    by_cases hs : start ≤ length
    · rw [ite_eq_left hs]
      cases hf : first start with
      | none => exact .stop fun _ => hf
      | some s =>
        obtain ⟨h1, h2, h3, h4⟩ := h start s hs hf
        dsimp only
        by_cases hc : slot s 0 = slot s 1 ∧ last = some (slot s 0)
        · rw [ite_eq_left hc]
          exact .skip hs hf hc.1 hc.2 (ih _ _ (by omega))
        · rw [ite_eq_right hc]
          refine .take hs hf hc ?_
          by_cases he : slot s 1 = slot s 0
          · rw [ite_eq_left he]
            have := h4 (slot s 1) (by omega) (by omega)
            exact .skip h3 this he.symm (by rw [he]) (by rw [← he]; exact ih _ _ (by omega))
          · rw [ite_eq_right he]
            exact ih _ _ (by omega)
    · rw [ite_eq_right hs]
      exact .stop fun h => absurd h hs

/-- Only one list of matches is as the paragraph describes. -/
theorem Matches.unique {first : Nat → Option Slots} {length start : Nat} {last : Option Nat}
    {ms ms' : List Slots} (h : Matches first length start last ms)
    (h' : Matches first length start last ms') : ms = ms' := by
  induction h generalizing ms' with
  | stop h =>
    cases h' with
    | stop _ => rfl
    | skip h1 h2 => rw [h h1] at h2; cases h2
    | take h1 h2 => rw [h h1] at h2; cases h2
  | skip h1 h2 h3 h4 _ ih =>
    cases h' with
    | stop h => rw [h h1] at h2; cases h2
    | skip _ h6 _ _ h7 => rw [h2] at h6; cases h6; exact ih h7
    | take _ h6 h7 => rw [h2] at h6; cases h6; exact absurd ⟨h3, h4⟩ h7
  | take h1 h2 h3 _ ih =>
    cases h' with
    | stop h => rw [h h1] at h2; cases h2
    | skip _ h6 h7 h8 => rw [h2] at h6; cases h6; exact absurd ⟨h7, h8⟩ h3
    | take _ h6 _ h7 => rw [h2] at h6; cases h6; rw [ih h7]

theorem search_leftmost {n : Node} (hp : plain n = true) (hn : numbered n = true) {empty : Slots}
    (he : 2 ≤ empty.length) : Leftmost (search (program n) points empty) points.length := by
  intro start s hs hf
  rw [search_first hp hs] at hf
  have key : ∀ (l start : Nat), start + l = points.length + 1 →
      ((List.range' start l).flatMap (matchesAt points n empty)).head? = some s →
      start ≤ slot s 0 ∧ slot s 0 ≤ slot s 1 ∧ slot s 1 ≤ points.length ∧
        ∀ j, start ≤ j → j ≤ slot s 0 →
          ((List.range' j (points.length + 1 - j)).flatMap (matchesAt points n empty)).head? = some s := by
    intro l
    induction l with
    | zero => intro start _ h; cases h
    | succ l ih =>
      intro start hl h
      have h0 := h
      rw [List.range'_succ, List.flatMap_cons, List.head?_append] at h
      cases hm : matchesAt points n empty start with
      | nil =>
        rw [hm] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) (by omega) h
        refine ⟨by omega, h2, h3, fun j hj hj' => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [show points.length + 1 - start = l + 1 by omega]; exact h0
        · exact h4 j hj hj'
      | cons a m =>
        rw [hm] at h
        cases h
        obtain ⟨h1, h2, h3⟩ := matchesAt_slots (points := points) hn he (j := start) (by omega)
          (s := s) (by rw [hm]; simp)
        refine ⟨by omega, by omega, h3, fun j hj hj' => ?_⟩
        obtain rfl : j = start := by omega
        rw [show points.length + 1 - j = l + 1 by omega]; exact h0
  obtain ⟨h1, h2, h3, h4⟩ := key _ start (by omega) hf
  exact ⟨h1, h2, h3, fun j hj hj' => by rw [search_first hp (by omega)]; exact h4 j hj hj'⟩

/-- `all(re, text, groups)`. -/
def all (P : List Op) (points : List Nat) (empty : Slots) : List Slots :=
  allLoop (search P points empty) points.length (points.length + 2) 0 none

/-- `find_all` gives the matches from left to right. Each search starts where the last match
ended, an empty match that starts there is left out, and the search then goes on from the next
scalar value (std.regex-matching). -/
theorem all_matches {n : Node} (hp : plain n = true) (hn : numbered n = true) {empty : Slots}
    (he : 2 ≤ empty.length) :
    Matches (search (program n) points empty) points.length 0 none (all (program n) points empty) :=
  allLoop_matches (search_leftmost hp hn he) _ _ _ (by omega)

/-! ## The parts between the matches -/

/-- `between(chars, s, e)`. -/
def between (points : List Nat) (s e : Nat) : List Nat := (points.take e).drop s

/-- `replaced`, from the end of the last match, where `to` gives what stands for a match. -/
def replaced (points : List Nat) (to : Slots → List Nat) : Nat → List Slots → List Nat
  | start, [] => between points start points.length
  | start, s :: ms => between points start (slot s 0) ++ (to s ++ replaced points to (slot s 1) ms)

/-- `split`, from the end of the last match. -/
def split (points : List Nat) : Nat → List Slots → List (List Nat)
  | start, [] => [between points start points.length]
  | start, s :: ms => between points start (slot s 0) :: split points (slot s 1) ms

theorem between_append {s m e : Nat} (h : s ≤ m) (h' : m ≤ e) :
    between points s m ++ between points m e = between points s e := by
  unfold between
  have h1 : points.take m = (points.take e).take m := by rw [List.take_take, Nat.min_eq_left h']
  rw [h1]
  generalize points.take e = l
  have h2 : (l.take m).drop s = (l.drop s).take (m - s) := List.drop_take
  rw [h2]
  have h3 : l.drop m = (l.drop s).drop (m - s) := by rw [List.drop_drop]; congr 1; omega
  rw [h3, List.take_append_drop]

/-- The parts that `split` gives and the matches between them make the text, one after another,
so that a replacement of each match by itself leaves the text as it was. A text without a match
gives itself alone (std.regex-replacing). -/
theorem replaced_self {first : Nat → Option Slots} (h : Leftmost first points.length)
    {start : Nat} {last : Option Nat} {ms : List Slots} (hs : start ≤ points.length)
    (hm : Matches first points.length start last ms) :
    replaced points (fun s => between points (slot s 0) (slot s 1)) start ms =
      between points start points.length ∧
    (split points start ms).length = ms.length + 1 := by
  suffices H : ∀ from' ≤ start, from' ≤ points.length →
      replaced points (fun s => between points (slot s 0) (slot s 1)) from' ms =
        between points from' points.length ∧ (split points from' ms).length = ms.length + 1 from
    H start (Nat.le_refl _) hs
  clear hs
  induction hm with
  | stop _ => exact fun _ _ _ => ⟨rfl, rfl⟩
  | skip h1 h2 _ _ _ ih =>
    intro f hf hf'
    have := (h _ _ h1 h2).1
    exact ih f (by omega) hf'
  | take h1 h2 _ _ ih =>
    intro f hf hf'
    obtain ⟨h3, h4, h5, -⟩ := h _ _ h1 h2
    obtain ⟨h6, h7⟩ := ih _ (Nat.le_refl _) h5
    refine ⟨?_, by rw [split, List.length_cons, h7, List.length_cons]⟩
    rw [replaced, h6, between_append h4 h5, between_append (by omega) (by omega)]

/-- `re.replace_first(text, to)`, where `to` gives what stands for a match. -/
def replaceFirst (P : List Op) (points : List Nat) (empty : Slots) (to : Slots → List Nat) : List Nat :=
  replaced points to 0 (search P points empty 0).toList

/-- `replace_first` replaces the match of `find`, which is the first of `find_all`, and leaves the
text before it and after it. A text without a match stays as it is (std.regex-replacing). -/
theorem replaceFirst_eq (P : List Op) (points : List Nat) (empty : Slots) (to : Slots → List Nat) :
    (search P points empty 0).toList = (all P points empty).take 1 ∧
    replaceFirst P points empty to = match search P points empty 0 with
      | none => points
      | some s => points.take (slot s 0) ++ (to s ++ points.drop (slot s 1)) := by
  unfold replaceFirst all allLoop
  rw [ite_eq_left (Nat.zero_le _)]
  cases search P points empty 0 with
  | none => exact ⟨rfl, by simp [replaced, between]⟩
  | some s => exact ⟨by simp, by simp [replaced, between]⟩

end Stilt.Library.Regex
