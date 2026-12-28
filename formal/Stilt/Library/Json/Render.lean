import Stilt.Library.Json.Position

/-!
# Writing JSON text

`render` of `std.json` (std.json-rendering). A value holds its strings as UTF-8, and `quoted`
writes one byte by byte: a byte above 127 is part of a character that is written as itself, so
`quoted_eq` says that this is what the source does character by character. `parse_render` says
that `parse` reads back what `render` writes.
-/

namespace Stilt.Library.Json

open Encoding (Scalar encode)

/-- `",".join(parts)`. -/
def commas : List (List Nat) → List Nat
  | [] => []
  | [p] => p
  | p :: ps => p ++ 44 :: commas ps

/-- The lowercase hexadecimal digit of a number below 16. -/
def lowerHex (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- What `quoted` pushes for the character `c`: `{c:0>4x}` has two zeros and two digits for a
character below U+0020. -/
def quoteChar (c : Nat) : List Nat :=
  if c = 34 then [92, 34]
  else if c = 92 then [92, 92]
  else if c = 8 then [92, 98]
  else if c = 9 then [92, 116]
  else if c = 10 then [92, 110]
  else if c = 12 then [92, 102]
  else if c = 13 then [92, 114]
  else if c < 32 then [92, 117, 48, 48, lowerHex (c / 16), lowerHex (c % 16)]
  else encode c

/-- `quoted(s)`, on the characters of `s`. -/
def quotedChars (cs : List Nat) : List Nat := 34 :: (cs.flatMap quoteChar ++ [34])

/-- `quoted(s)`, on the UTF-8 of `s`. -/
def quoted (s : List Nat) : List Nat :=
  34 :: (s.flatMap (fun b => if b < 128 then quoteChar b else [b]) ++ [34])

theorem quoted_eq (cs : List Nat) : quoted (cs.flatMap encode) = quotedChars cs := by
  unfold quoted quotedChars
  rw [List.flatMap_assoc]
  congr 2
  refine congrArg List.flatten (List.map_congr_left fun c _ => ?_)
  by_cases h : c < 128
  · have : encode c = [c] := by unfold encode; rw [ite_eq_left h]
    simp [this, h]
  · have hb : ∀ b ∈ encode c, ¬ b < 128 := by
      intro b hb
      unfold encode at hb
      rw [ite_eq_right h] at hb
      split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
      split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    have hq : quoteChar c = encode c := by
      unfold quoteChar
      repeat rw [ite_eq_right (by omega)]
    rw [hq]
    clear hq
    generalize encode c = l at hb ⊢
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.flatMap_cons, ite_eq_right (hb b (by simp)), ih fun b h => hb b (by simp [h])]
      rfl

mutual

/-- `render(v)`. -/
def render : Value → List Nat
  | .null => nullText
  | .bool b => if b then trueText else falseText
  | .number text => text
  | .text s => quoted s
  | .array items => 91 :: (commas (renderItems items) ++ [93])
  | .object members => 123 :: (commas (renderMembers members) ++ [125])

/-- `items.map(render)`. -/
def renderItems : List Value → List (List Nat)
  | [] => []
  | v :: vs => render v :: renderItems vs

/-- `members.map(|(k, x)| "{quoted(k)}:{render(x)}")`. -/
def renderMembers : List (List Nat × Value) → List (List Nat)
  | [] => []
  | (k, v) :: ms => (quoted k ++ 58 :: render v) :: renderMembers ms

end

theorem renderItems_eq (vs : List Value) : renderItems vs = vs.map render := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [renderItems, ih]; rfl

mutual

/-- A value whose numbers are numbers of the grammar, with at most `n` arrays and objects
inside one another. -/
def Fine (n : Nat) : Value → Prop
  | .number text => Number text
  | .array items => 1 ≤ n ∧ FineItems (n - 1) items
  | .object members => 1 ≤ n ∧ FineMembers (n - 1) members
  | _ => True

def FineItems (n : Nat) : List Value → Prop
  | [] => True
  | v :: vs => Fine n v ∧ FineItems n vs

def FineMembers (n : Nat) : List (List Nat × Value) → Prop
  | [] => True
  | (_, v) :: ms => Fine n v ∧ FineMembers n ms

end

/-! ## What is written is JSON -/

/-- `quoted` writes every string as one of the grammar, with the same text (std.json-rendering). -/
theorem quoted_chars {s : List Nat} : ∃ w, Chars w s ∧ quoted s = 34 :: (w ++ [34]) := by
  refine ⟨_, ?_, rfl⟩
  induction s with
  | nil => exact .nil
  | cons b s ih =>
    rw [List.flatMap_cons]
    have letter : ∀ {e : Nat}, (e, b) ∈ escapes → Chars ([92, e] ++ s.flatMap
        (fun b => if b < 128 then quoteChar b else [b])) (b :: s) := fun h =>
      .escape (.letter h) ih
    by_cases h128 : ¬ b < 128
    · rw [ite_eq_right h128]; exact .byte (by omega) (by omega) (by omega) ih
    replace h128 := Decidable.not_not.1 h128
    rw [ite_eq_left h128]
    by_cases h32 : ¬ b < 32
    · by_cases h1 : b = 34
      · subst h1; exact letter (by decide)
      by_cases h2 : b = 92
      · subst h2; exact letter (by decide)
      have hq : quoteChar b = [b] := by
        have : encode b = [b] := by unfold encode; rw [ite_eq_left h128]
        unfold quoteChar
        rw [this]
        repeat rw [ite_eq_right (by omega)]
      rw [hq]; exact .byte (by omega) h1 h2 ih
    · have unit : ∀ {w}, Hex4 w b → Chars (92 :: 117 :: w ++ s.flatMap
          (fun b => if b < 128 then quoteChar b else [b])) (b :: s) := fun h => by
        have he : encode b = [b] := by unfold encode; rw [ite_eq_left h128]
        have := Chars.escape (.unit h (.inl (by omega))) ih
        rwa [he] at this
      have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨
          b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨
          b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨
          b = 30 ∨ b = 31 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;>
        first
        | exact letter (by decide)
        | exact unit ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

mutual

theorem render_reads {d n : Nat} (hd : d + n = 512) (v : Value) (h : Fine n v) :
    Reads d (.value v) (render v) := by
  cases v with
  | null => exact .null
  | bool b => cases b with
    | true => exact .true
    | false => exact .false
  | number text => exact .number h
  | text s =>
    obtain ⟨w, hw, he⟩ := quoted_chars (s := s)
    rw [render, he]; exact .text hw
  | array items =>
    obtain ⟨h1, h2⟩ := h
    cases items with
    | nil => exact .noElements (by omega) ws_nil
    | cons v vs => exact .array (by omega) (renderItems_reads (by omega) v vs h2)
  | object members =>
    obtain ⟨h1, h2⟩ := h
    cases members with
    | nil => exact .noMembers (by omega) ws_nil
    | cons m ms => exact .object (by omega) (renderMembers_reads (by omega) m ms h2)

theorem renderItems_reads {d n : Nat} (hd : d + n = 512) (v : Value) (vs : List Value)
    (h : FineItems n (v :: vs)) : Reads d (.elements (v :: vs)) (commas (renderItems (v :: vs))) := by
  have hv := render_reads hd v h.1
  cases vs with
  | nil =>
    have := Reads.element ws_nil hv ws_nil
    rw [List.append_nil, List.nil_append] at this; exact this
  | cons u us => exact .elements ws_nil hv ws_nil (renderItems_reads hd u us h.2)

theorem renderMembers_reads {d n : Nat} (hd : d + n = 512) (m : List Nat × Value)
    (ms : List (List Nat × Value)) (h : FineMembers n (m :: ms)) :
    Reads d (.members (m :: ms)) (commas (renderMembers (m :: ms))) := by
  obtain ⟨k, v⟩ := m
  have hv := render_reads hd v h.1
  obtain ⟨w, hw, he⟩ := quoted_chars (s := k)
  cases ms with
  | nil =>
    have := Reads.member ws_nil hw ws_nil ws_nil hv ws_nil
    simp only [renderMembers, commas, he]
    simpa using this
  | cons m ms =>
    have := Reads.members ws_nil hw ws_nil ws_nil hv ws_nil (renderMembers_reads hd m ms h.2)
    simp only [renderMembers, commas, he] at this ⊢
    simpa using this

end

/-- `parse` reads back what `render` writes, for a value whose numbers are JSON's and which
nests at most 512 arrays and objects (std.json-rendering). -/
theorem parse_render {v : Value} (h : Fine 512 v) : parse (render v) = .ok v := by
  have : parseBytes (render v) = .ok v := parseBytes_ok.2
    ⟨[], render v, [], ws_nil, render_reads (Nat.zero_add 512) v h, ws_nil, by simp⟩
  unfold parse; rw [this]; rfl

/-- `render` writes no whitespace of its own. -/
example : render (.object [([97], .array [.null, .bool true, .number [45, 49, 101, 51]])]) =
    "{\"a\":[null,true,-1e3]}".toList.map Char.toNat := by decide

example : render (.text ([34, 92, 9, 1] ++ encode 233)) =
    [34, 92, 34, 92, 92, 92, 116, 92, 117, 48, 48, 48, 49, 195, 169, 34] := by decide

end Stilt.Library.Json
