import Stilt.Library.Json.RoundTrip

/-!
# Tuples, records and variants, and the errors of reading

The rest of the round trip (std.json-reading), the rules for the members that a record finds,
and the error that reading raises, which is the first in the order it reads
(std.json-read-errors).
-/

namespace Stilt.Library.Json

variable {T A B : Type}

/-! ## Tuples -/

/-- Each field of `x` is read back from what it writes. -/
def Fields.Return : {T : Type} → Fields T → T → Prop
  | _, .nil, _ => True
  | _, .cons _ c rest, (a, b) => Returns c a ∧ rest.Return b

theorem tuple_ok {fs : Fields T} {path : List Nat} {i : Nat} {x : T} {vs : List Value}
    (h : fs.writeTuple path i x = .ok vs) (hx : fs.Return x) (path' : List Nat) :
    vs.length = fs.names.length ∧ ∀ pre : List Value,
      fs.readTuple path' pre.length (pre ++ vs) = .ok x := by
  induction fs generalizing i vs with
  | nil => cases h; exact ⟨rfl, fun _ => rfl⟩
  | @cons A B name c rest ih =>
    obtain ⟨a, b⟩ := x
    unfold Fields.writeTuple at h
    replace h := bind_ok.1 h
    obtain ⟨v, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := h
    cases h
    obtain ⟨h3, h4⟩ := ih h2 hx.2
    refine ⟨by simp [Fields.names, h3], fun pre => ?_⟩
    unfold Fields.readTuple
    have hg : ((pre ++ v :: us)[pre.length]?).getD .null = v := by simp
    rw [hg, hx.1 _ _ h1]
    show (rest.readTuple path' (pre.length + 1) (pre ++ v :: us) >>= _) = _
    have := h4 (pre ++ [v])
    rw [List.length_append, List.append_assoc] at this
    rw [show pre ++ v :: us = pre ++ ([v] ++ us) from rfl]
    rw [show pre.length + 1 = pre.length + [v].length from rfl, this]; rfl

/-- A tuple is written as an array of its fields and read from an array of exactly as many
(std.json-reading). -/
theorem tuple_returns {fs : Fields T} {name : String} {x : T} (h : fs.Return x) :
    Returns (tuple fs name) x := by
  intro path v hv path'
  replace hv := map_ok.1 hv
  obtain ⟨vs, hv, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := tuple_ok hv h path'
  show (if vs.length = fs.names.length then fs.readTuple path' 0 vs else _) = _
  rw [ite_eq_left h1]; exact h2 []

/-! ## Records -/

/-- Of two members with one name, the last is read. -/
theorem found_append (name : List Nat) (ms : List (List Nat × Value)) (m : List Nat × Value) :
    Fields.found name (ms ++ [m]) = if m.1 = name then some m.2 else Fields.found name ms := by
  simp [Fields.found]

theorem found_none {name : List Nat} {ms : List (List Nat × Value)} :
    Fields.found name ms = none ↔ ∀ m ∈ ms, m.1 ≠ name := by
  suffices h : ∀ ms : List (List Nat × Value), Fields.found name ms.reverse = none ↔
      ∀ m ∈ ms, m.1 ≠ name by
    have := h ms.reverse
    rw [List.reverse_reverse] at this
    simpa using this
  intro ms
  induction ms with
  | nil => simp [Fields.found]
  | cons m ms ih =>
    rw [List.reverse_cons, found_append]
    by_cases h : m.1 = name <;> simp [h, ih]

/-- A record reads nothing of an object but the last member of each of its fields' names. So the
members that no field names are ignored, wherever they stand (std.json-reading). -/
theorem record_ignores {fs : Fields T} {path : List Nat} {ms ms' : List (List Nat × Value)}
    (h : ∀ name ∈ fs.names, Fields.found name ms = Fields.found name ms') :
    fs.readRecord path ms = fs.readRecord path ms' := by
  induction fs with
  | nil => rfl
  | cons name c rest ih =>
    unfold Fields.readRecord Fields.readField
    rw [h name (by simp [Fields.names]), ih fun n hn => h n (by simp [Fields.names, hn])]

/-- A field that no member names reads as `None` when its type is an `Option`, and raises
`Missing` with its path otherwise (std.json-read-errors). -/
theorem field_missing {c : Json A} {ms : List (List Nat × Value)} {name path : List Nat}
    (h : ∀ m ∈ ms, m.1 ≠ name) :
    Fields.readField c ms name path = match c.missing with
      | some a => .ok a
      | none => .error (.missing (atMember path name)) := by
  unfold Fields.readField
  rw [found_none.2 h]
  rfl

theorem record_names {fs : Fields T} {path : List Nat} {x : T} {ms : List (List Nat × Value)}
    (h : fs.writeRecord path x = .ok ms) : ms.map Prod.fst = fs.names := by
  induction fs generalizing ms with
  | nil => cases h; rfl
  | cons name c rest ih =>
    obtain ⟨a, b⟩ := x
    unfold Fields.writeRecord at h
    replace h := bind_ok.1 h
    obtain ⟨v, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := h
    cases h
    simp [Fields.names, ih h2]

theorem found_cons_ne {name : List Nat} {m : List Nat × Value} {ms : List (List Nat × Value)}
    (h : m.1 ≠ name) : Fields.found name (m :: ms) = Fields.found name ms := by
  simp [Fields.found, h]

theorem found_cons_eq {name : List Nat} {v : Value} {ms : List (List Nat × Value)}
    (h : ∀ m ∈ ms, m.1 ≠ name) : Fields.found name ((name, v) :: ms) = some v := by
  suffices ∀ (ms : List (List Nat × Value)) (o : Option Value), (∀ m ∈ ms, m.1 ≠ name) →
      ms.foldl (fun found m => if m.1 = name then some m.2 else found) o = o by
    simp only [Fields.found, List.foldl_cons, ↓reduceIte]; exact this ms _ h
  intro ms
  induction ms with
  | nil => intro o _; rfl
  | cons m ms ih =>
    intro o h
    rw [List.foldl_cons, ite_eq_right (h m (by simp))]
    exact ih o fun m hm => h m (by simp [hm])

theorem record_ok {fs : Fields T} {path : List Nat} {x : T} {ms : List (List Nat × Value)}
    (h : fs.writeRecord path x = .ok ms) (hx : fs.Return x) (hn : fs.names.Nodup)
    (path' : List Nat) : fs.readRecord path' ms = .ok x := by
  induction fs generalizing ms with
  | nil => cases h; rfl
  | cons name c rest ih =>
    obtain ⟨a, b⟩ := x
    unfold Fields.writeRecord at h
    replace h := bind_ok.1 h
    obtain ⟨v, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := h
    cases h
    have hn := List.nodup_cons.1 hn
    have hus : ∀ m ∈ us, m.1 ≠ name := fun m hm he => hn.1 (by
      rw [← he, ← record_names h2]; exact List.mem_map_of_mem hm)
    have hr := ih h2 hx.2 hn.2
    have hi : rest.readRecord path' ((name, v) :: us) = rest.readRecord path' us :=
      record_ignores fun n hn' => found_cons_ne fun he => hn.1 (by
        rw [show name = n from he]; exact hn')
    unfold Fields.readRecord Fields.readField
    rw [found_cons_eq hus, hi, hr]
    show (c.read _ v >>= _) = _
    rw [hx.1 _ _ h1]; rfl

/-- A record is written as an object with a member for each field, in the order of its fields,
and read back. The fields of a record have different names (std.json-reading). -/
theorem record_returns {fs : Fields T} {name : String} {x : T} (h : fs.Return x)
    (hn : fs.names.Nodup) : Returns (record fs name) x := by
  intro path v hv path'
  replace hv := map_ok.1 hv
  obtain ⟨ms, hv, rfl⟩ := hv
  exact record_ok hv h hn path'

/-! ## Variants -/

/-- A variant as a declaration makes it: `get` is the inverse of `make`, and the payload is
`()`, or the tuple of one or more fields. -/
structure Case.Lawful (c : Case T) : Prop where
  get_make : ∀ x p, c.get x = some p → c.make p = x
  payload : (∀ path p, c.payload.write path p = .ok .null) ∧ (∀ path, (c.payload.read path .null).toBool = true) ∨
    (∀ path p, c.payload.write path p ≠ .ok .null) ∧ ∀ path, (c.payload.read path .null).toBool = false

/-- What `write` makes of the JSON of a payload. -/
def named (name : List Nat) : Value → Value
  | .null => .text name
  | items => .object [(name, items)]

theorem writeCases_none {cs : List (Case T)} {path : List Nat} {x : T} {out : Value}
    (h : ∀ c ∈ cs, c.get x = none) : writeCases path x cs out = .ok out := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold writeCases; rw [h c (by simp)]
    exact ih fun c hc => h c (by simp [hc])

theorem writeCases_one {pre post : List (Case T)} {c : Case T} {path : List Nat} {x : T}
    {p : c.Payload} {out : Value} (h1 : ∀ c' ∈ pre, c'.get x = none) (hc : c.get x = some p)
    (h2 : ∀ c' ∈ post, c'.get x = none) :
    writeCases path x (pre ++ c :: post) out =
      (c.payload.write (atMember path c.name) p).map (named c.name) := by
  induction pre with
  | nil =>
    show writeCases path x (c :: post) out = _
    unfold writeCases; rw [hc]
    dsimp only
    cases c.payload.write (atMember path c.name) p with
    | error e => rfl
    | ok v =>
      show writeCases path x post _ = _
      rw [writeCases_none h2]
      cases v <;> rfl
  | cons c' pre ih =>
    show writeCases path x (c' :: (pre ++ c :: post)) out = _
    rw [writeCases, h1 c' (by simp)]
    exact ih fun c hc => h1 c (by simp [hc])

theorem readCases_skip {pre post : List (Case T)} {name : List Nat} {path : List Nat} {v : Value}
    (hv : v = .text name ∨ ∃ items, v = .object [(name, items)]) (h : ∀ c ∈ pre, c.name ≠ name) :
    readCases path v (pre ++ post) = readCases path v post := by
  induction pre with
  | nil => rfl
  | cons c pre ih =>
    have hb : (name == c.name) = false := by
      simpa using fun he => h c (by simp) he.symm
    have ih := ih fun c hc => h c (by simp [hc])
    show readCases path v (c :: (pre ++ post)) = _
    rcases hv with rfl | ⟨items, rfl⟩ <;>
    · conv => lhs; unfold readCases
      simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- A value of a type with variants is written by the one variant that it is, as the variant's
name when it has no payload, and otherwise as an object with that one member. It is read back.
The variants of a type have different names (std.json-reading). -/
theorem variants_returns {cs pre post : List (Case T)} {c : Case T} {name : String} {x : T}
    {p : c.Payload} (hcs : cs = pre ++ c :: post) (hc : c.get x = some p)
    (h1 : ∀ c' ∈ pre, c'.get x = none) (h2 : ∀ c' ∈ post, c'.get x = none)
    (hn : ∀ c' ∈ pre, c'.name ≠ c.name) (hl : c.Lawful) (hp : Returns c.payload p) :
    Returns (variants cs name) x := by
  subst hcs
  intro path v hv path'
  have hv : writeCases path x (pre ++ c :: post) .null = .ok v := hv
  rw [writeCases_one h1 hc h2] at hv
  replace hv := map_ok.1 hv
  obtain ⟨u, hu, hv⟩ := hv
  have hm := hl.get_make x p hc
  have hs : ∃ r, v = named c.name u ∧ readCases path' v (pre ++ c :: post) = r ∧ r = .ok (some x) := by
    refine ⟨_, hv.symm, rfl, ?_⟩
    rcases hl.payload with ⟨hw, hr⟩ | ⟨hw, hr⟩
    · obtain rfl : u = .null := by rw [hw] at hu; cases hu; rfl
      have hv : v = .text c.name := hv.symm
      rw [readCases_skip (.inl hv) hn, hv]
      unfold readCases
      have hb : c.bare path' = true := hr path'
      simp only [hb, beq_self_eq_true, Bool.and_self, ↓reduceIte, hp _ _ hu, Except.map, hm]
    · have hv : v = .object [(c.name, u)] := by
        rw [← hv]
        cases u with
        | null => exact absurd hu (hw _ _)
        | _ => rfl
      rw [readCases_skip (.inr ⟨u, hv⟩) hn, hv]
      unfold readCases
      have hb : c.bare path' = false := hr path'
      simp only [hb, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, hp _ _ hu,
        Except.map, hm]
  obtain ⟨r, -, h3, rfl⟩ := hs
  show (match readCases path' v (pre ++ c :: post) with
    | .ok (some x) => _ | .ok none => _ | .error e => _) = _
  rw [h3]

/-! ## Errors -/

/-- The error of a list is that of its first element that doesn't read, at that element's path
(std.json-read-errors). -/
theorem readAll_error {c : Json T} {path : List Nat} {i : Nat} {vs : List Value} {e : Failure} :
    readAll c path i vs = .error e ↔ ∃ pre v post xs, vs = pre ++ v :: post ∧
      readAll c path i pre = .ok xs ∧ c.read (atIndex path (i + pre.length)) v = .error e := by
  induction vs generalizing i with
  | nil =>
    refine ⟨fun h => (by cases h), fun ⟨pre, v, post, xs, h, _⟩ => ?_⟩
    cases pre <;> cases h
  | cons v vs ih =>
    constructor
    · intro h
      unfold readAll at h
      replace h := bind_error.1 h
      rcases h with h | ⟨x, h1, h⟩
      · exact ⟨[], v, vs, [], rfl, rfl, h⟩
      replace h := bind_error.1 h
      rcases h with h | ⟨xs, h2, h⟩
      · obtain ⟨pre, u, post, xs, rfl, h2, h3⟩ := ih.1 h
        refine ⟨v :: pre, u, post, x :: xs, rfl, ?_, ?_⟩
        · unfold readAll; rw [h1, h2]; rfl
        · rw [List.length_cons, show i + (pre.length + 1) = i + 1 + pre.length by omega]; exact h3
      · cases h
    · rintro ⟨pre, u, post, xs, h, h2, h3⟩
      cases pre with
      | nil =>
        cases h
        unfold readAll; exact bind_error.2 (.inl h3)
      | cons w pre =>
        cases h
        unfold readAll at h2 ⊢
        replace h2 := bind_ok.1 h2
        obtain ⟨x, h1, h2⟩ := h2
        replace h2 := bind_ok.1 h2
        obtain ⟨ys, h2, -⟩ := h2
        refine bind_error.2 (.inr ⟨x, h1, bind_error.2 (.inl (ih.2 ⟨pre, u, post, ys, rfl, h2, ?_⟩))⟩)
        rw [List.length_cons, show i + (pre.length + 1) = i + 1 + pre.length by omega] at h3
        exact h3

theorem firstChars_cons (n b : Nat) (r : List Nat) : firstChars n (b :: r) =
    if 0x80 ≤ b ∧ b < 0xc0 then b :: firstChars n r
    else match n with
      | 0 => []
      | n + 1 => b :: firstChars n r := by
  cases n <;> rfl

/-- The JSON found at a mismatch is cut to its first 40 characters (std.json-read-errors). -/
theorem firstChars_eq (n : Nat) {cs : List Nat} (h : ∀ c ∈ cs, Encoding.Scalar c) :
    firstChars n (cs.flatMap Encoding.encode) = (cs.take n).flatMap Encoding.encode := by
  have tail : ∀ (n : Nat) (t r : List Nat), (∀ b ∈ t, 0x80 ≤ b ∧ b < 0xc0) →
      firstChars n (t ++ r) = t ++ firstChars n r := by
    intro n t r ht
    induction t with
    | nil => rfl
    | cons b t ih =>
      rw [List.cons_append, firstChars_cons, ite_eq_left (ht b (by simp)),
        ih fun b hb => ht b (by simp [hb])]
      rfl
  have parts : ∀ c, Encoding.Scalar c → ∃ b t, Encoding.encode c = b :: t ∧
      ¬ (0x80 ≤ b ∧ b < 0xc0) ∧ ∀ b ∈ t, 0x80 ≤ b ∧ b < 0xc0 := by
    intro c hc
    unfold Encoding.Scalar at hc
    unfold Encoding.encode
    split
    · exact ⟨c, [], rfl, by omega, fun _ h => by cases h⟩
    split
    · refine ⟨_, _, rfl, by omega, fun b hb => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    split
    · refine ⟨_, _, rfl, by omega, fun b hb => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · refine ⟨_, _, rfl, by omega, fun b hb => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  induction cs generalizing n with
  | nil => cases n <;> rfl
  | cons c cs ih =>
    obtain ⟨b, t, he, hb, ht⟩ := parts c (h c (by simp))
    have ih := fun n => ih n fun c hc => h c (by simp [hc])
    rw [List.flatMap_cons, he, List.cons_append, firstChars_cons, ite_eq_right hb]
    cases n with
    | zero => rfl
    | succ n =>
      show b :: firstChars n (t ++ _) = _
      rw [tail n t _ ht, ih, List.take_succ_cons, List.flatMap_cons, he]; rfl

/-! ## Examples

The type `{ id: i64, tags: List<str> }` of the source, and an `Option` inside another. -/

def ascii (s : String) : List Nat := s.toList.map Char.toNat

def sample : Json (Int × List (List Nat) × Unit) :=
  record (.cons (ascii "id") (int .i64 "i64") (.cons (ascii "tags") (list str "List<str>") .nil))
    "Sample"

/-- `to_text`, whose panics are `none`. -/
def toText {T : Type} (c : Json T) (x : T) : Option (List Nat) :=
  (c.write (ascii "$") x).toOption.map render

/-- `from_text`, whose syntax errors are `none`. -/
def fromText {T : Type} (c : Json T) (text : List Nat) : Option (Except Failure T) :=
  (parse text).toOption.map (c.read (ascii "$"))

#guard toText sample (7, [ascii "x"], ()) = some (ascii "{\"id\":7,\"tags\":[\"x\"]}")
#guard fromText sample (ascii "{\"tags\": [], \"id\": 2, \"more\": 1}") = some (.ok (2, [], ()))
#guard fromText sample (ascii "{\"id\": 2}") = some (.error (.missing (ascii "$.tags")))
#guard fromText sample (ascii "{\"id\": 1, \"tags\": [\"a\", 3], \"id\": 2}") =
  some (.error (.mismatch (ascii "$.tags[1]") "str" (ascii "3")))
#guard fromText (int .u8 "u8") (ascii "300") = some (.error (.mismatch (ascii "$") "u8" (ascii "300")))
#guard fromText (int .i8 "i8") (ascii "-0") = some (.ok 0)
#guard fromText (int .u8 "u8") (ascii "-0") = some (.ok 0)
#guard fromText (int .i8 "i8") (ascii "-0.0") =
  some (.error (.mismatch (ascii "$") "i8" (ascii "-0.0")))
#guard fromText (option (option bool "Option<bool>") "Option<Option<bool>>") (ascii "null") =
  some (.ok none)

end Stilt.Library.Json
