import Stilt.Library.Json.Errors
import Stilt.Library.Json.Local

/-!
# Where `parse` fails, second half

No JSON text goes on with the byte at the position where `parse` fails (`parse_rejects`), and
the failure has the line and the column of that position, counted from 1 (`position_eq`), as
std.json-parsing says.
-/

namespace Stilt.Library.Json

open Encoding (Scalar encode)

/-! ## Values are local -/

/-- `value` at the first byte `b` after the whitespace. -/
def dispatch (turns depth b : Nat) (r : List Nat) : Read Value :=
  if (b = 91 ∨ b = 123) ∧ depth = 512 then .error r
  else if b = 110 then (word nullText r).map fun p => (.null, p.2)
  else if b = 116 then (word trueText r).map fun p => (.bool true, p.2)
  else if b = 102 then (word falseText r).map fun p => (.bool false, p.2)
  else if b = 34 then (string r).map fun p => (.text p.1, p.2)
  else if b = 91 then
    (fun r => (fun q => (fun c q => if c = 93 then .ok (Value.array [], q.tail)
      else (array turns (depth + 1) [] q).map fun p => (Value.array p.1, p.2)) (peek q) q) (space r)) r.tail
  else if b = 123 then
    (fun r => (fun q => (fun c q => if c = 125 then .ok (Value.object [], q.tail)
      else (object turns (depth + 1) [] q).map fun p => (Value.object p.1, p.2)) (peek q) q) (space r)) r.tail
  else if b = 45 ∨ isDigit b then number r
  else .error r

theorem value_eq (turns depth : Nat) (r : List Nat) :
    value (turns + 1) depth r = dispatch turns depth (peek (space r)) (space r) := rfl

/-- `array` after an element. -/
def afterElement (turns depth : Nat) (items : List Value) (c : Nat) (q : List Nat) :
    Read (List Value) :=
  if c = 93 then .ok (items, q.tail)
  else if c ≠ 44 then .error q
  else array turns depth items q.tail

theorem array_eq (turns depth : Nat) (items : List Value) (r : List Nat) :
    array (turns + 1) depth items r = value turns depth r >>= fun p =>
      afterElement turns depth (items ++ [p.1]) (peek (space p.2)) (space p.2) := rfl

/-- `object` after a member. -/
def afterMember (turns depth : Nat) (members : List (List Nat × Value)) (c : Nat) (q : List Nat) :
    Read (List (List Nat × Value)) :=
  if c = 125 then .ok (members, q.tail)
  else if c ≠ 44 then .error q
  else object turns depth members q.tail

/-- `object` after a member's name. -/
def afterName (turns depth : Nat) (members : List (List Nat × Value)) (name : List Nat) (c : Nat)
    (q : List Nat) : Read (List (List Nat × Value)) :=
  if c ≠ 58 then .error q
  else (fun r => value turns depth r >>= fun p =>
    afterMember turns depth (members ++ [(name, p.1)]) (peek (space p.2)) (space p.2)) q.tail

/-- `object` at the first byte `c` after the whitespace. -/
def atName (turns depth : Nat) (members : List (List Nat × Value)) (c : Nat) (q : List Nat) :
    Read (List (List Nat × Value)) :=
  if c ≠ 34 then .error q
  else string q >>= fun p => afterName turns depth members p.1 (peek (space p.2)) (space p.2)

theorem object_eq (turns depth : Nat) (members : List (List Nat × Value)) (r : List Nat) :
    object (turns + 1) depth members r = atName turns depth members (peek (space r)) (space r) := rfl

theorem value_local (turns : Nat) :
    (∀ d r, LocalAt (value turns d) r) ∧ (∀ d items r, LocalAt (array turns d items) r) ∧
      ∀ d members r, LocalAt (object turns d members) r := by
  induction turns with
  | zero => exact ⟨fun _ _ => .error _, fun _ _ _ => .error _, fun _ _ _ => .error _⟩
  | succ turns ih =>
    obtain ⟨ihv, iha, iho⟩ := ih
    refine ⟨fun d r => ?_, fun d items r => ?_, fun d members r => ?_⟩
    · refine .space (f := fun r => dispatch turns d (peek r) r) (.peek (f := dispatch turns d) ?_)
      refine .ite (fun _ => .error _) fun _ =>
        .ite (fun _ => .map (g := fun _ => Value.null) (word_local _ _)) fun _ =>
        .ite (fun _ => .map (g := fun _ => Value.bool true) (word_local _ _)) fun _ =>
        .ite (fun _ => .map (g := fun _ => Value.bool false) (word_local _ _)) fun _ =>
        .ite (fun _ => .map (g := Value.text) (string_local _)) fun _ => .ite (fun _ => ?_) fun _ =>
        .ite (fun _ => ?_) fun _ => .ite (fun _ => number_local _) fun _ => .error _
      · exact .tail (.space (.peek (f := fun c q => if c = 93 then .ok (Value.array [], q.tail)
          else (array turns (d + 1) [] q).map fun p => (Value.array p.1, p.2)) (.ite (fun _ => .tail (.ok _ _)) fun _ =>
          .map (g := Value.array) (iha _ _ _))))
      · exact .tail (.space (.peek (f := fun c q => if c = 125 then .ok (Value.object [], q.tail)
          else (object turns (d + 1) [] q).map fun p => (Value.object p.1, p.2)) (.ite (fun _ => .tail (.ok _ _)) fun _ =>
          .map (g := Value.object) (iho _ _ _))))
    · refine .bind (g := fun v r =>
        (fun q => afterElement turns d (items ++ [v]) (peek q) q) (space r)) (ihv d r) fun v s _ => ?_
      exact .space (.peek (f := afterElement turns d (items ++ [v])) (.ite (fun _ => .tail (.ok _ _))
        fun _ => .ite (fun _ => .error _) fun _ => .tail (iha _ _ _)))
    · refine .space (f := fun r => atName turns d members (peek r) r)
        (.peek (f := atName turns d members) (.ite (fun _ => .error _) fun _ => ?_))
      refine .bind (g := fun name r =>
        (fun q => afterName turns d members name (peek q) q) (space r)) (string_local _)
        fun name s _ => ?_
      refine .space (.peek (f := afterName turns d members name)
        (.ite (fun _ => .error _) fun _ => .tail (f := fun r => value turns d r >>= fun p =>
          afterMember turns d (members ++ [(name, p.1)]) (peek (space p.2)) (space p.2)) ?_))
      refine .bind (g := fun v r =>
        (fun q => afterMember turns d (members ++ [(name, v)]) (peek q) q) (space r)) (ihv d _)
        fun v s _ => ?_
      exact .space (.peek (f := afterMember turns d (members ++ [(name, v)]))
        (.ite (fun _ => .tail (.ok _ _)) fun _ => .ite (fun _ => .error _) fun _ =>
          .tail (iho _ _ _)))

/-! ## Turns -/

theorem tail_length {r : List Nat} {b : Nat} (h : peek r = b) (hb : b ≠ 0) :
    r.tail.length + 1 = r.length := by
  have := congrArg List.length (of_peek h hb)
  rw [List.length_cons] at this; omega

/-- More turns than `enough` change nothing. So `parse`, whose source counts none, does what
the source does. -/
theorem value_turns (t : Nat) : ∀ t',
    (∀ d r, d ≤ 512 → 2 * r.length + 2 ≤ t → 2 * r.length + 2 ≤ t' →
      value t d r = value t' d r) ∧
    (∀ d items r, d ≤ 512 → 2 * r.length + 3 ≤ t → 2 * r.length + 3 ≤ t' →
      array t d items r = array t' d items r) ∧
    ∀ d members r, d ≤ 512 → 2 * r.length + 3 ≤ t → 2 * r.length + 3 ≤ t' →
      object t d members r = object t' d members r := by
  induction t with
  | zero => exact fun _ => ⟨fun _ _ _ h => (by omega), fun _ _ _ _ h => (by omega),
      fun _ _ _ _ h => by omega⟩
  | succ t ih =>
    intro t'
    cases t' with
    | zero => exact ⟨fun _ _ _ _ h => (by omega), fun _ _ _ _ _ h => (by omega),
        fun _ _ _ _ _ h => by omega⟩
    | succ t' =>
      obtain ⟨ihv, iha, iho⟩ := ih t'
      refine ⟨fun d r hd h h' => ?_, fun d items r hd h h' => ?_, fun d members r hd h h' => ?_⟩
      · rw [value_eq, value_eq]
        have hs := space_length r
        generalize space r = q at *
        unfold dispatch
        by_cases h1 : (peek q = 91 ∨ peek q = 123) ∧ d = 512
        · rw [ite_eq_left h1, ite_eq_left h1]
        rw [ite_eq_right h1, ite_eq_right h1]
        congr 4
        · by_cases h2 : peek q = 91
          · rw [ite_eq_left h2, ite_eq_left h2]
            have hl := tail_length h2 (by decide)
            have hs' := space_length q.tail
            have : ¬ d = 512 := fun h => h1 ⟨.inl h2, h⟩
            dsimp only
            rw [iha _ _ _ (by omega) (by omega) (by omega)]
          rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : peek q = 123
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hl := tail_length h3 (by decide)
            have hs' := space_length q.tail
            have : ¬ d = 512 := fun h => h1 ⟨.inr h3, h⟩
            dsimp only
            rw [iho _ _ _ (by omega) (by omega) (by omega)]
          rw [ite_eq_right h3, ite_eq_right h3]
      · rw [array_eq, array_eq, ihv d r hd (by omega) (by omega)]
        cases hv : value t' d r with
        | error e => rfl
        | ok p =>
          obtain ⟨v, s⟩ := p
          obtain ⟨a, w, -, hw, hr⟩ := (reads_ok _).1 _ _ _ _ hd hv
          obtain ⟨b, w', rfl, -⟩ := reads_head hw
          have hl := congrArg List.length hr
          simp only [List.length_append, List.length_cons] at hl
          have hs := space_length s
          show afterElement _ _ _ _ _ = afterElement _ _ _ _ _
          dsimp only
          generalize space s = q at *
          unfold afterElement
          by_cases h2 : peek q = 44
          · have := tail_length h2 (by decide)
            rw [iha _ _ _ hd (by omega) (by omega)]
          · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [object_eq, object_eq]
        have hs := space_length r
        generalize space r = q at *
        unfold atName
        by_cases h1 : peek q ≠ 34
        · rw [ite_eq_left h1, ite_eq_left h1]
        have h1 := Decidable.not_not.1 h1
        rw [ite_eq_right (not_not_intro h1), ite_eq_right (not_not_intro h1)]
        cases hn : string q with
        | error e => rfl
        | ok p =>
          obtain ⟨name, s⟩ := p
          obtain ⟨w, -, rfl⟩ := string_ok h1 hn
          have hs' := space_length s
          simp only [List.length_append, List.length_cons] at hs
          show afterName _ _ _ _ _ _ = afterName _ _ _ _ _ _
          dsimp only
          generalize space s = q at *
          unfold afterName
          by_cases h2 : peek q ≠ 58
          · rw [ite_eq_left h2, ite_eq_left h2]
          have h2 := Decidable.not_not.1 h2
          rw [ite_eq_right (not_not_intro h2), ite_eq_right (not_not_intro h2)]
          have hl := tail_length h2 (by decide)
          dsimp only
          rw [ihv d _ hd (by omega) (by omega)]
          cases hv : value t' d q.tail with
          | error e => rfl
          | ok p =>
            obtain ⟨v, s⟩ := p
            obtain ⟨a, w, -, -, hr⟩ := (reads_ok _).1 _ _ _ _ hd hv
            have hl' := congrArg List.length hr
            simp only [List.length_append] at hl'
            have hs := space_length s
            show afterMember _ _ _ _ _ = afterMember _ _ _ _ _
            dsimp only
            generalize space s = q at *
            unfold afterMember
            by_cases h2 : peek q = 44
            · have := tail_length h2 (by decide)
              rw [iho _ _ _ hd (by omega) (by omega)]
            · rw [ite_eq_left h2, ite_eq_left h2]

/-! ## The byte at the failure -/

/-- `parse` with a number of turns, giving the bytes left too. -/
def parseTurns (turns : Nat) (text : List Nat) : Read Value :=
  value turns 0 text >>= fun p => if space p.2 ≠ [] then .error (space p.2) else .ok (p.1, [])

theorem parseBytes_turns {turns : Nat} {text : List Nat} (h : enough text ≤ turns) :
    parseBytes text = (parseTurns turns text).map Prod.fst := by
  unfold parseBytes parseTurns
  rw [(value_turns (enough text) turns).1 0 text (by omega) (Nat.le_refl _) h]
  cases value turns 0 text with
  | error e => rfl
  | ok p => show ite _ _ _ = Except.map _ (ite _ _ _); split <;> rfl

theorem parseTurns_local (turns : Nat) (text : List Nat) : LocalAt (parseTurns turns) text := by
  refine .bind (g := fun v r => if space r ≠ [] then .error (space r) else .ok (v, []))
    ((value_local turns).1 0 text) fun v r _ => ?_
  obtain ⟨a, ha, hr, hs⟩ := space_spec r
  by_cases h : space r = []
  · refine ⟨r, ?_, fun c e x he => ?_⟩
    · simp [h, left]
    · simp [h, left] at he
  · refine ⟨a, ?_, fun c e x he => ?_⟩
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, left]; exact hr
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, left] at he ⊢
      rw [he] at hs
      have : space (a ++ c :: x) = c :: x := space_append ha fun b hb => hs b hb
      rw [this]; rfl

/-- No JSON text begins with what stands before the failure and the byte at the failure. -/
theorem parse_rejects {text p e : List Nat} {c : Nat} (h : parseBytes text = .error (c :: e))
    (ht : text = p ++ c :: e) (x : List Nat) (v : Value) : ¬ Text (p ++ c :: x) v := by
  intro hv
  have h1 := parseBytes_ok.2 hv
  have hg : enough text ≤ enough text + enough (p ++ c :: x) := by omega
  have hg' : enough (p ++ c :: x) ≤ enough text + enough (p ++ c :: x) := by omega
  rw [parseBytes_turns hg] at h
  rw [parseBytes_turns hg'] at h1
  obtain ⟨p', hp, hl⟩ := parseTurns_local (enough text + enough (p ++ c :: x)) text
  have h := map_error.1 h
  rw [h] at hp hl
  have : p' = p := List.append_cancel_right (hp.symm.trans ht)
  subst this
  rw [hl c e x rfl] at h1
  cases h1

/-! ## Lines and columns -/

/-- The line and the column of what follows the characters `cs`: a line for each U+000A, and
in the last line a column for each scalar value. -/
def lineColumn (cs : List Nat) : Nat × Nat :=
  (1 + cs.count 10, 1 + (cs.reverse.takeWhile (· ≠ 10)).length)

/-- One turn of the loop of `fail`. -/
def step (p : Nat × Nat) (b : Nat) : Nat × Nat :=
  if b = 10 then (p.1 + 1, 1) else if b < 0x80 ∨ b ≥ 0xc0 then (p.1, p.2 + 1) else p

theorem position_fold (before : List Nat) : position before = before.foldl step (1, 1) := by
  have loop : ∀ (f : Nat → Nat × Nat → Id (ForInStep (Nat × Nat))),
      (∀ b p, f b p = .yield (step p b)) →
        ∀ (bs : List Nat) (p : Nat × Nat), forIn bs p f = (pure (bs.foldl step p) : Id _) := by
    intro f hf bs
    induction bs with
    | nil => intro p; rfl
    | cons b bs ih =>
      intro p
      rw [List.forIn_cons, hf]
      exact ih _
  unfold position
  dsimp only
  rw [loop]
  · rfl
  · intro b p
    unfold step
    split
    · rfl
    · split <;> rfl

theorem step_encode (c : Nat) (p : Nat × Nat) :
    (encode c).foldl step p = if c = 10 then (p.1 + 1, 1) else (p.1, p.2 + 1) := by
  have skip : ∀ (p : Nat × Nat) b, 0x80 ≤ b → b < 0xc0 → step p b = p := fun p b h1 h2 => by
    unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have lead : ∀ (p : Nat × Nat) b, 0xc0 ≤ b → step p b = (p.1, p.2 + 1) := fun p b h => by
    unfold step; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  unfold encode
  split
  · simp only [List.foldl_cons, List.foldl_nil, step]
    by_cases h : c = 10
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]
  split
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [lead _ (0xC0 + c / 64) (by omega), skip _ (0x80 + c % 64) (by omega) (by omega),
      ite_eq_right (by omega)]
  split
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [lead _ (0xE0 + c / 4096) (by omega), skip _ (0x80 + c / 64 % 64) (by omega) (by omega),
      skip _ (0x80 + c % 64) (by omega) (by omega), ite_eq_right (by omega)]
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [lead _ (0xF0 + c / 262144) (by omega),
      skip _ (0x80 + c / 4096 % 64) (by omega) (by omega),
      skip _ (0x80 + c / 64 % 64) (by omega) (by omega),
      skip _ (0x80 + c % 64) (by omega) (by omega), ite_eq_right (by omega)]

/-- Lines and columns count from 1, columns in scalar values, and a line ends at each
U+000A. -/
theorem position_eq (cs : List Nat) : position (cs.flatMap encode) = lineColumn cs := by
  rw [position_fold]
  suffices h : ∀ cs : List Nat,
      (cs.reverse.flatMap encode).foldl step (1, 1) = lineColumn cs.reverse by
    have := h cs.reverse
    rwa [List.reverse_reverse] at this
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, List.flatMap_append, List.foldl_append, ih]
    simp only [List.flatMap_singleton]
    rw [step_encode]
    unfold lineColumn
    by_cases h : c = 10
    · simp [h]; omega
    · simp [h]; omega

/-- `parse` raises at the first character that no JSON text goes on with, or at the end of a
text that begins one, and gives the line and the column of the position (std.json-parsing). -/
theorem parse_error {text : List Nat} {line column : Nat} (h : parse text = .error (line, column)) :
    ∃ p e, text = p ++ e ∧ position p = (line, column) ∧ (∃ x v, Text (p ++ x) v) ∧
      (∀ v, ¬ Text text v) ∧ ∀ c e', e = c :: e' → ∀ x v, ¬ Text (p ++ c :: x) v := by
  unfold parse at h
  cases hp : parseBytes text with
  | ok v => rw [hp] at h; cases h
  | error e =>
    rw [hp] at h
    obtain ⟨p, x, v, ht, hv⟩ := parse_viable hp
    have h : position (text.take (text.length - e.length)) = (line, column) := by
      simpa [Except.mapError] using h
    refine ⟨p, e, ht, ?_, ⟨x, v, hv⟩, fun v hv => ?_, fun c e' he x v => ?_⟩
    · rw [← h, ht, List.length_append, Nat.add_sub_cancel, List.take_left]
    · rw [parseBytes_ok.2 hv] at hp; cases hp
    · subst he; exact parse_rejects hp ht x v

/-! Examples of the source and of the paragraph: the 513th array, and lone surrogates. -/

#guard position [91, 49, 44, 10, 32, 50, 44] = (2, 4)
#guard (parse [91, 49, 44, 10, 32, 50, 44, 93]).toOption.isNone
#guard (parse (List.replicate 512 91 ++ List.replicate 512 93)).toOption.isSome
#guard match parse (List.replicate 513 91 ++ List.replicate 513 93) with
  | .error p => p = (1, 513)
  | .ok _ => false
#guard match parse [34, 92, 117, 68, 67, 48, 48, 34] with
  | .error p => p = (1, 5)
  | .ok _ => false
#guard match parse [34, 92, 117, 68, 56, 48, 48, 92, 110, 34] with
  | .error p => p = (1, 9)
  | .ok _ => false

end Stilt.Library.Json
