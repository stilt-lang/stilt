import Stilt.Library.Regex.Parse

/-!
# Patterns that match a text

`escape(text)` gives a pattern that matches exactly `text` (std.regex-replacing), when `text`
has at most 100,000 characters (`escape_spec`). For a longer text the paragraph is false: the
pattern is `TooLarge` (`escape_tooLarge`).
-/

namespace Stilt.Library.Regex

/-- `"\\.+*?()|[]\{}^$".contains(c)`. -/
def special (c : Nat) : Bool := [92, 46, 43, 42, 63, 40, 41, 124, 91, 93, 123, 125, 94, 36].contains c

/-- `escape(text)`. -/
def escape (text : List Nat) : List Nat :=
  text.flatMap fun c => if special c then [92, c] else [c]

/-- The pattern of one character. -/
def one (c : Nat) : Node := .chars [(c, c)]

/-- The node that `sequence` makes of its items. -/
def joined : List Node → Node
  | [] => .empty
  | [n] => n
  | ns => .seq ns

theorem quantifier_escape (cs : List Nat) (offset : Nat) :
    quantifier ⟨escape cs, offset, 0, 0⟩ = false := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    unfold escape
    rw [List.flatMap_cons]
    by_cases h : special c = true
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      simp only [special, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq, not_or] at h
      simp [quantifier, Parser.peek, h]

theorem escaped_special {c : Nat} (h : special c = true) (rest : List Nat) (offset at' : Nat) :
    escaped ⟨c :: rest, offset, 0, 0⟩ at' false =
      .ok (one c, ⟨rest, offset + Parser.width c, 0, 0⟩) := by
  simp only [special, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-- One character of the text: the parser reads it as itself. -/
theorem single_escape (c : Nat) (rest : List Nat) (offset turns : Nat) :
    ∃ offset', single (turns + 1) ⟨(if special c then [92, c] else [c]) ++ rest, offset, 0, 0⟩ =
      .ok (one c, ⟨rest, offset', 0, 0⟩) ∧
      ∃ d t, (if special c then [92, c] else [c]) ++ rest = d :: t ∧ d ≠ 124 ∧ d ≠ 41 := by
  by_cases h : special c = true
  · rw [ite_eq_left h]
    exact ⟨_, escaped_special h rest _ _, 92, c :: rest, rfl, by decide, by decide⟩
  · rw [ite_eq_right h]
    simp only [special, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq, not_or] at h
    refine ⟨offset + Parser.width c, ?_, c, rest, rfl, by omega, by omega⟩
    unfold single
    simp [Parser.peek, Parser.next, h, one]

theorem sequence_escape (cs : List Nat) : ∀ (turns : Nat) (items : List Node) (offset : Nat),
    cs.length + 2 ≤ turns → ∃ offset', sequence turns items ⟨escape cs, offset, 0, 0⟩ =
      .ok (joined (items ++ cs.map one), ⟨[], offset', 0, 0⟩) := by
  induction cs with
  | nil =>
    intro turns items offset h
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by omega⟩
    refine ⟨offset, ?_⟩
    unfold sequence
    rw [ite_eq_right (by simp [escape, Parser.more])]
    simp only [List.map_nil, List.append_nil]
    rcases items with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  | cons c cs ih =>
    intro turns items offset h
    rw [List.length_cons] at h
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 + 1 := ⟨turns - 2, by omega⟩
    obtain ⟨o1, h1, d, t, h2, h3, h4⟩ := single_escape c (escape cs) offset n
    obtain ⟨o2, h5⟩ := ih (n + 1) (items ++ [one c]) o1 (by omega)
    refine ⟨o2, ?_⟩
    have he : escape (c :: cs) = (if special c then [92, c] else [c]) ++ escape cs := rfl
    rw [he]
    unfold sequence
    rw [ite_eq_left (by rw [h2]; exact ⟨rfl, h3, h4⟩), h1]
    simp only [bind, Except.bind]
    unfold quantified
    rw [quantifier_escape]
    simp only [Bool.not_false, ↓reduceIte]
    rw [h5]; simp

theorem size_joined (cs : List Nat) : size (joined (cs.map one)) = cs.length := by
  have key : ∀ cs : List Nat, sizes (cs.map one) = cs.length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons, sizes, ih, List.length_cons]; simp [one, size]; omega
  rcases cs with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · show size (.seq ((a :: b :: l).map one)) = _
    rw [size, key]

theorem length_escape (cs : List Nat) : cs.length ≤ (escape cs).length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have he : escape (c :: cs) = (if special c then [92, c] else [c]) ++ escape cs := rfl
    rw [he, List.length_append, List.length_cons]
    split <;> simp <;> omega

theorem parse_escape (cs : List Nat) : parse (escape cs) =
    if cs.length > 100000 then .error .tooLarge else .ok (joined (cs.map one), 0) := by
  have hl := length_escape cs
  obtain ⟨o, h⟩ := sequence_escape cs (4 * (escape cs).length + 3) [] 0 (by omega)
  have ha : alternatives (turns (escape cs).length) ⟨escape cs, 0, 0, 0⟩ =
      .ok (joined (cs.map one), ⟨[], o, 0, 0⟩) := by
    show alternatives (4 * (escape cs).length + 3 + 1) _ = _
    unfold alternatives
    rw [h]
    simp only [bind, Except.bind]
    unfold others
    rfl
  unfold parse
  rw [ha]
  simp only [bind, Except.bind, Parser.more, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, size_joined]

/-- The pattern that `escape` gives for a text of more than 100,000 characters doesn't
compile. -/
theorem escape_tooLarge {text : List Nat} (h : 100000 < text.length) :
    compile (escape text) = .error .tooLarge := by
  unfold compile; rw [parse_escape, ite_eq_left h]; rfl

theorem hit_one {points : List Nat} {c i : Nat} :
    hit points [(c, c)] i = true ↔ points[i]? = some c := by
  unfold hit
  cases points[i]? with
  | none => simp
  | some x => simp [within]; omega

theorem choicesSeq_one (points cs : List Nat) (k : Cont) (i : Nat) (s : Slots) :
    choicesSeq points (cs.map one) k i s =
      if cs.isPrefixOf (points.drop i) then k (i + cs.length) s else [] := by
  induction cs generalizing i with
  | nil => simp [choicesSeq]
  | cons c cs ih =>
    rw [List.map_cons, choicesSeq, one, choices]
    show (if hit points [(c, c)] i = true then choicesSeq points (cs.map one) k (i + 1) s
      else []) = _
    rw [ih]
    by_cases h : points[i]? = some c
    · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
      rw [ite_eq_left (hit_one.2 h), List.drop_eq_getElem_cons hi, he]
      simp only [List.isPrefixOf_cons_cons, beq_self_eq_true, Bool.true_and, List.length_cons]
      rw [show i + 1 + cs.length = i + (cs.length + 1) by omega]
    · rw [ite_eq_right fun hh => h (hit_one.1 hh), ite_eq_right]
      intro hp
      cases hd : points.drop i with
      | nil => rw [hd] at hp; cases hp
      | cons x l =>
        rw [hd] at hp
        have h0 : points[i]? = some x := by
          have := congrArg (·[0]?) hd
          simpa [List.getElem?_drop] using this
        simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq] at hp
        exact h (by rw [h0, hp.1])

theorem choices_joined (points cs : List Nat) (k : Cont) (i : Nat) (s : Slots) :
    choices points (joined (cs.map one)) k i s =
      if cs.isPrefixOf (points.drop i) then k (i + cs.length) s else [] := by
  rcases cs with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [joined, choices]
  · have := choicesSeq_one points [a] k i s
    rwa [List.map_cons, List.map_nil, choicesSeq, choicesSeq] at this
  · exact choicesSeq_one points (a :: b :: l) k i s

theorem plain_joined (cs : List Nat) : plain (joined (cs.map one)) = true := by
  have key : ∀ cs : List Nat, allPlain (cs.map one) = true := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons, allPlain, ih]; rfl
  rcases cs with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · exact key _

theorem head_flatMap {A B : Type} (P : A → Bool) (f : A → B) (xs : List A) :
    (xs.flatMap fun x => if P x then [f x] else []).head? = (xs.find? P).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.find?_cons]
    cases h : P x with
    | true => simp
    | false => simpa using ih

/-- The pattern that `escape` gives matches exactly its text: a search gives the leftmost place
where the text stands, from its first scalar value to its last (std.regex-replacing). -/
theorem escape_spec {text : List Nat} (h : text.length ≤ 100000) :
    ∃ program, compile (escape text) = .ok (program, 0) ∧
      ∀ points start, start ≤ points.length → search program points [none, none] start =
        ((List.range' start (points.length + 1 - start)).find? fun j =>
          text.isPrefixOf (points.drop j)).map fun j => [some j, some (j + text.length)] := by
  refine ⟨program (joined (text.map one)), ?_, fun points start hs => ?_⟩
  · unfold compile; rw [parse_escape, ite_eq_right (by omega)]; rfl
  · rw [search_first (plain_joined text) hs, ← head_flatMap]
    congr 1
    refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
    unfold matchesAt
    rw [choices_joined]; rfl

#guard escape (ascii "1+1=2?") = ascii "1\\+1=2\\?"

end Stilt.Library.Regex
