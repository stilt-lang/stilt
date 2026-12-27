import Stilt.Lexical.Chars

/-!
# Source text

A source file is a sequence of bytes. `read` turns it into the characters that the
lexer reads, or finds the byte at which it breaks the rule of lexical.source-text.
-/

namespace Stilt.Lexical.Source

/-- The character that a byte-order mark encodes. -/
def mark : Char := '\uFEFF'

/-- The bytes of a character. -/
noncomputable def encoded (c : Char) : ByteArray := [c].utf8Encode

/-! ## The rule -/

/-- `LineEnds cs t`: the characters `cs`, whose every `\r` stands before a `\n`, are read as the
text `t`, where each `\r\n` is a `\n`. -/
inductive LineEnds : List Char → Text → Prop where
  | nil : LineEnds [] []
  | crlf {cs t : List Char} : LineEnds cs t → LineEnds ('\r' :: '\n' :: cs) ('\n' :: t)
  | char {c : Char} {cs t : List Char} : c ≠ '\r' → LineEnds cs t → LineEnds (c :: cs) (c :: t)

/-- Where the first character of `r` can't be read: `r` begins with a byte-order mark at the start
of the file, which `first` says, with no character's encoding, or with a lone `\r`. -/
inductive Breaks (first : Bool) (r : ByteArray) : Prop where
  | mark (v : ByteArray) : first → r = encoded mark ++ v → Breaks first r
  | bytes : r ≠ ByteArray.empty → (∀ (c : Char) (v : ByteArray), r ≠ encoded c ++ v) →
      Breaks first r
  | lone (v : ByteArray) : r = encoded '\r' ++ v →
      (∀ v' : ByteArray, v ≠ encoded '\n' ++ v') → Breaks first r

/-! ## The reader -/

/-- Decodes the characters of `b` from the byte `i` on, up to the first byte that begins no
character's encoding, if there is one. Each character takes a byte at least, so `fuel` characters
are enough for a file of `fuel` bytes. -/
def decode (b : ByteArray) : (fuel i : Nat) → List Char × Option Nat
  | 0, _ => ([], none)
  | n + 1, i =>
    if i < b.size then
      match b.utf8DecodeChar? i with
      | none => ([], some i)
      | some c =>
        let (cs, bad) := decode b n (i + c.utf8Size)
        (c :: cs, bad)
    else ([], none)

/-- Reads `\r\n` as `\n`, or finds a lone `\r`. `i` is the byte of the first character. -/
def lineEnds : (i : Nat) → List Char → Except Nat Text
  | _, [] => .ok []
  | i, c :: cs =>
    if c = '\r' then
      match cs with
      | '\n' :: cs => (lineEnds (i + 2) cs).map ('\n' :: ·)
      | _ => .error i
    else (lineEnds (i + c.utf8Size) cs).map (c :: ·)

/-- The text of a source file, or the byte of its first fault. -/
def read (b : ByteArray) : Except Nat Text :=
  let (cs, bad) := decode b b.size 0
  if cs.head? = some mark then .error 0
  else match lineEnds 0 cs, bad with
    | .error i, _ => .error i
    | .ok _, some i => .error i
    | .ok t, none => .ok t

/-! ## The reader follows the rule -/

theorem decode_at (cs : List Char) (r : ByteArray) :
    (cs.utf8Encode ++ r).utf8DecodeChar? cs.utf8Encode.size = r.utf8DecodeChar? 0 := by
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
  congr 1
  exact ByteArray.extract_append_eq_right rfl (by simp)

theorem size_encoded (c : Char) : (encoded c).size = c.utf8Size := by
  simp [encoded, List.utf8Encode_singleton]

theorem cons_encoded (c : Char) (cs : List Char) :
    (c :: cs).utf8Encode = encoded c ++ cs.utf8Encode := List.utf8Encode_cons

theorem encode_cons (c : Char) (cs : List Char) (r : ByteArray) :
    (c :: cs).utf8Encode ++ r = encoded c ++ (cs.utf8Encode ++ r) := by
  rw [cons_encoded, ByteArray.append_assoc]

theorem decodes (c : Char) (b : ByteArray) : (encoded c ++ b).utf8DecodeChar? 0 = some c :=
  List.utf8DecodeChar?_utf8Encode_singleton_append

/-- The reader decodes what is encoded, and stops at a byte that begins no character. -/
theorem decode_encoded {r : ByteArray} (h : r = ByteArray.empty ∨ r.utf8DecodeChar? 0 = none)
    (cs : List Char) : ∀ (ds : List Char) (n : Nat), cs.utf8Encode.size + r.size ≤ n →
      decode (ds.utf8Encode ++ (cs.utf8Encode ++ r)) n ds.utf8Encode.size
        = (cs, if r = ByteArray.empty then none else some (ds.utf8Encode.size + cs.utf8Encode.size))
    := by
  induction cs with
  | nil =>
    intro ds n hn
    simp only [List.utf8Encode_nil, ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add,
      Nat.add_zero] at hn ⊢
    by_cases hr : r = ByteArray.empty
    · subst hr
      cases n <;> simp [decode]
    · have hpos : 0 < r.size := Nat.pos_of_ne_zero fun h => hr (ByteArray.size_eq_zero_iff.1 h)
      cases n with
      | zero => omega
      | succ n =>
        have hnone := h.resolve_left hr
        simp only [decode, decode_at, hnone, ByteArray.size_append]
        rw [ite_eq_left (by omega), ite_eq_right hr]
  | cons c cs ih =>
    intro ds n hn
    have hc := size_encoded c
    have := c.utf8Size_pos
    rw [encode_cons]
    simp only [cons_encoded, ByteArray.size_append, hc] at hn ⊢
    cases n with
    | zero => omega
    | succ n =>
      simp only [decode, decode_at, decodes,
        ByteArray.size_append, hc]
      rw [ite_eq_left (by omega)]
      have := ih (ds ++ [c]) n (by omega)
      rw [List.utf8Encode_append, ByteArray.append_assoc, ByteArray.size_append] at this
      change decode (_ ++ (encoded c ++ _)) n (_ + (encoded c).size) = _ at this
      rw [hc] at this
      have hc' : [c].utf8Encode.size = c.utf8Size := hc
      simp only [this, hc', Nat.add_assoc]

theorem decode_none {r : ByteArray} :
    r.utf8DecodeChar? 0 = none ↔ ∀ (c : Char) (v : ByteArray), r ≠ encoded c ++ v := by
  constructor
  · rintro h c v rfl
    rw [decodes] at h
    cases h
  · intro h
    cases hc : r.utf8DecodeChar? 0 with
    | none => rfl
    | some c =>
      obtain ⟨v, hv⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some hc
      exact absurd (by rw [hv, encoded, List.utf8Encode_singleton]) (h c v)

/-- Every file is some characters, then nothing or bytes that begin no character. -/
theorem split (b : ByteArray) : ∃ (cs : List Char) (r : ByteArray), b = cs.utf8Encode ++ r
    ∧ (r = ByteArray.empty ∨ r.utf8DecodeChar? 0 = none) := by
  have key : ∀ n (b : ByteArray), b.size ≤ n → ∃ (cs : List Char) (r : ByteArray), b = cs.utf8Encode ++ r
      ∧ (r = ByteArray.empty ∨ r.utf8DecodeChar? 0 = none) := by
    intro n
    induction n with
    | zero =>
      intro b hb
      exact ⟨[], b, by simp, .inl (ByteArray.size_eq_zero_iff.1 (by omega))⟩
    | succ n ih =>
      intro b hb
      cases hc : b.utf8DecodeChar? 0 with
      | none => exact ⟨[], b, by simp, .inr hc⟩
      | some c =>
        obtain ⟨v, hv⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some hc
        rw [← List.utf8Encode_singleton] at hv
        change b = encoded c ++ v at hv
        have hs := congrArg ByteArray.size hv
        have := c.utf8Size_pos
        simp only [ByteArray.size_append, size_encoded] at hs
        obtain ⟨cs, r, hr, h⟩ := ih v (by omega)
        exact ⟨c :: cs, r, by rw [hv, hr, encode_cons], h⟩
  exact key _ b (Nat.le_refl _)

theorem LineEnds.unique {cs t t' : List Char} (h : LineEnds cs t) (h' : LineEnds cs t') :
    t = t' := by
  induction h generalizing t' with
  | nil => cases h'; rfl
  | crlf _ ih =>
    cases h' with
    | crlf h' => rw [ih h']
    | char hc _ => exact absurd rfl hc
  | char hc _ ih =>
    cases h' with
    | crlf _ => exact absurd rfl hc
    | char _ h' => rw [ih h']

/-- What `lineEnds` finds: a text, or a lone `\r` after characters that it reads. -/
theorem lineEnds_spec (i : Nat) (cs : List Char) :
    match lineEnds i cs with
    | .ok t => LineEnds cs t
    | .error j => ∃ ds es t, cs = ds ++ '\r' :: es ∧ LineEnds ds t ∧ es.head? ≠ some '\n'
        ∧ j = i + ds.utf8Encode.size := by
  fun_induction lineEnds i cs with
  | case1 => exact .nil
  | case2 i cs ih =>
    cases h : lineEnds (i + 2) cs with
    | ok t => rw [h] at ih; exact .crlf ih
    | error j =>
      rw [h] at ih
      obtain ⟨ds, es, t, rfl, hd, he, rfl⟩ := ih
      refine ⟨'\r' :: '\n' :: ds, es, _, rfl, .crlf hd, he, ?_⟩
      have h1 := size_encoded '\r'
      have h2 := size_encoded '\n'
      rw [cons_encoded, cons_encoded]
      simp only [ByteArray.size_append, h1, h2]
      have : '\r'.utf8Size = 1 := by decide
      have : '\n'.utf8Size = 1 := by decide
      omega
  | case3 i cs hcs =>
    refine ⟨[], cs, [], rfl, .nil, ?_, by simp⟩
    intro h
    cases cs with
    | nil => cases h
    | cons d cs =>
      simp only [List.head?_cons, Option.some.injEq] at h
      exact hcs _ (by rw [h])
  | case4 i c cs hc ih =>
    cases h : lineEnds (i + c.utf8Size) cs with
    | ok t => rw [h] at ih; exact .char hc ih
    | error j =>
      rw [h] at ih
      obtain ⟨ds, es, t, rfl, hd, he, rfl⟩ := ih
      refine ⟨c :: ds, es, _, rfl, .char hc hd, he, ?_⟩
      rw [cons_encoded]
      simp only [ByteArray.size_append, size_encoded]
      omega

theorem lineEnds_ok {cs t : List Char} (h : LineEnds cs t) (i : Nat) : lineEnds i cs = .ok t := by
  induction h generalizing i with
  | nil => rfl
  | crlf _ ih => simp [lineEnds, ih, Except.map]
  | char hc _ ih =>
    rw [lineEnds.eq_def]
    simp [hc, ih, Except.map]

theorem newline_begins {r : ByteArray} {es : List Char}
    (hr : r = ByteArray.empty ∨ r.utf8DecodeChar? 0 = none) (he : es.head? ≠ some '\n') :
    ∀ v : ByteArray, es.utf8Encode ++ r ≠ encoded '\n' ++ v := by
  intro v hv
  have h := congrArg (·.utf8DecodeChar? 0) hv
  simp only [decodes] at h
  cases es with
  | nil =>
    simp only [List.utf8Encode_nil, ByteArray.empty_append] at h
    rcases hr with rfl | hr
    · exact absurd h (by decide)
    · rw [hr] at h
      cases h
  | cons c es =>
    rw [encode_cons, decodes] at h
    exact he h

/-- What `read` finds, for each file. -/
theorem read_spec (b : ByteArray) :
    match read b with
    | .ok t => ∃ cs, b = cs.utf8Encode ∧ cs.head? ≠ some mark ∧ LineEnds cs t
    | .error i => ∃ cs r t, b = cs.utf8Encode ++ r ∧ i = cs.utf8Encode.size
        ∧ cs.head? ≠ some mark ∧ LineEnds cs t ∧ Breaks cs.isEmpty r := by
  obtain ⟨cs, r, rfl, hr⟩ := Source.split b
  have hdec := decode_encoded hr cs [] (cs.utf8Encode ++ r).size (by simp)
  simp only [List.utf8Encode_nil, ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add]
    at hdec
  simp only [read, hdec]
  by_cases hm : cs.head? = some mark
  · rw [ite_eq_left hm]
    cases cs with
    | nil => cases hm
    | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      refine ⟨[], (mark :: cs).utf8Encode ++ r, [], by simp, by simp, by simp, .nil,
        .mark (cs.utf8Encode ++ r) rfl ?_⟩
      exact encode_cons _ _ _
  rw [ite_eq_right hm]
  have hl := lineEnds_spec 0 cs
  cases h : lineEnds 0 cs with
  | error j =>
    rw [h] at hl
    obtain ⟨ds, es, t, rfl, hd, he, rfl⟩ := hl
    refine ⟨ds, encoded '\r' ++ (es.utf8Encode ++ r), t, ?_, by simp, ?_, hd,
      .lone _ rfl (newline_begins hr he)⟩
    · rw [List.utf8Encode_append, cons_encoded]
      simp only [ByteArray.append_assoc]
    · intro hh
      apply hm
      cases ds with
      | nil => cases hh
      | cons d ds => exact hh
  | ok t =>
    rw [h] at hl
    by_cases hr' : r = ByteArray.empty
    · subst hr'
      rw [ite_eq_left rfl]
      exact ⟨cs, by simp, hm, hl⟩
    · rw [ite_eq_right hr']
      exact ⟨cs, r, t, rfl, rfl, hm, hl, .bytes hr' (decode_none.1 (hr.resolve_left hr'))⟩

/-- A file is read exactly when it is the UTF-8 encoding of some characters, the first of which is
no byte-order mark, and whose every `\r` stands before a `\n`. It is read with each `\r\n` as a
`\n` (lexical.source-text). -/
theorem read_eq_ok {b : ByteArray} {t : Text} : read b = .ok t ↔
    ∃ cs, b = cs.utf8Encode ∧ cs.head? ≠ some mark ∧ LineEnds cs t := by
  constructor
  · intro h
    have := read_spec b
    rwa [h] at this
  · rintro ⟨cs, rfl, hm, hl⟩
    have hdec := decode_encoded (.inl rfl) cs [] cs.utf8Encode.size (by simp)
    simp only [List.utf8Encode_nil, ByteArray.empty_append, ByteArray.size_empty,
      ByteArray.append_empty, ite_true] at hdec
    simp only [read, hdec, ite_eq_right hm, lineEnds_ok hl]

theorem cancel {c d : Char} {a b : ByteArray}
    (h : encoded c ++ a = encoded d ++ b) : c = d ∧ a = b := by
  have hcd := congrArg (·.utf8DecodeChar? 0) h
  simp only [decodes, Option.some.injEq] at hcd
  subst hcd
  exact ⟨rfl, (ByteArray.append_right_inj _).1 h⟩

theorem ne_empty (c : Char) (v : ByteArray) : encoded c ++ v ≠ ByteArray.empty := by
  intro h
  have := congrArg ByteArray.size h
  have hc := c.utf8Size_pos
  simp only [ByteArray.size_append, size_encoded, ByteArray.size_empty] at this
  omega

theorem Breaks.ne_empty {first : Bool} {r : ByteArray} (h : Breaks first r) :
    r ≠ ByteArray.empty := by
  cases h with
  | mark v _ e => rw [e]; exact Source.ne_empty _ _
  | bytes h _ => exact h
  | lone v e _ => rw [e]; exact Source.ne_empty _ _

/-- No longer text goes on where the end of a file or its first fault is. -/
theorem stops_unique {cs ds t u : List Char} {r v : ByteArray} {first : Bool}
    (h : cs.utf8Encode ++ r = ds.utf8Encode ++ v) (hcs : LineEnds cs t) (hds : LineEnds ds u)
    (hr : r = ByteArray.empty ∨ Breaks first r) (hf : first → cs = [] ∧ ds.head? ≠ some mark)
    (hlen : cs.length ≤ ds.length) : cs = ds := by
  induction hcs generalizing ds u with
  | nil =>
    simp only [List.utf8Encode_nil, ByteArray.empty_append] at h
    cases hds with
    | nil => rfl
    | crlf _ =>
      exfalso
      rw [encode_cons, encode_cons] at h
      rcases hr with rfl | ⟨w, _, e⟩ | ⟨_, hb⟩ | ⟨w, e, hn⟩
      · exact Source.ne_empty _ _ h.symm
      · exact absurd (cancel (e.symm.trans h)).1 (by decide)
      · exact hb _ _ h
      · exact hn _ (cancel (e.symm.trans h)).2
    | char hc _ =>
      exfalso
      rw [encode_cons] at h
      rcases hr with rfl | ⟨w, hfirst, e⟩ | ⟨_, hb⟩ | ⟨w, e, _⟩
      · exact Source.ne_empty _ _ h.symm
      · exact (hf hfirst).2 (by rw [← (cancel (e.symm.trans h)).1]; rfl)
      · exact hb _ _ h
      · exact hc (cancel (e.symm.trans h)).1.symm
  | crlf _ ih =>
    cases hds with
    | nil => simp at hlen
    | crlf hds =>
      simp only [encode_cons] at h
      rw [ih (cancel (cancel h).2).2 hds (fun e => absurd (hf e).1 (by simp)) (by simpa using hlen)]
    | char hc _ =>
      simp only [encode_cons] at h
      exact absurd (cancel h).1.symm hc
  | char hc _ ih =>
    cases hds with
    | nil => simp at hlen
    | crlf _ =>
      simp only [encode_cons] at h
      exact absurd (cancel h).1 hc
    | char _ hds =>
      simp only [encode_cons] at h
      have := cancel h
      rw [this.1, ih this.2 hds (fun e => absurd (hf e).1 (by simp)) (by simpa using hlen)]

/-- A file is read in one way, up to its end or its first fault. -/
theorem stops_eq {cs ds t u : List Char} {r v : ByteArray}
    (h : cs.utf8Encode ++ r = ds.utf8Encode ++ v) (hcs : LineEnds cs t) (hds : LineEnds ds u)
    (hm : cs.head? ≠ some mark) (hm' : ds.head? ≠ some mark)
    (hr : r = ByteArray.empty ∨ Breaks cs.isEmpty r)
    (hv : v = ByteArray.empty ∨ Breaks ds.isEmpty v) : cs = ds := by
  rcases Nat.le_total cs.length ds.length with hlen | hlen
  · exact stops_unique h hcs hds hr (fun e => ⟨List.isEmpty_iff.1 e, hm'⟩) hlen
  · exact (stops_unique h.symm hds hcs hv (fun e => ⟨List.isEmpty_iff.1 e, hm⟩) hlen).symm

/-- A file that breaks the rule is E0001 at the first byte that can't be read: a byte-order mark
at its start, a byte that begins no character's encoding, or a lone `\r`. All before it is read
(lexical.source-text). -/
theorem read_eq_error {b : ByteArray} {i : Nat} : read b = .error i ↔
    ∃ cs r t, b = cs.utf8Encode ++ r ∧ i = cs.utf8Encode.size ∧ cs.head? ≠ some mark
      ∧ LineEnds cs t ∧ Breaks cs.isEmpty r := by
  constructor
  · intro h
    have := read_spec b
    rwa [h] at this
  · rintro ⟨cs, r, t, rfl, rfl, hm, hl, hb⟩
    have hs := read_spec (cs.utf8Encode ++ r)
    cases h : read (cs.utf8Encode ++ r) with
    | error j =>
      rw [h] at hs
      obtain ⟨ds, v, u, hd, rfl, hm', hl', hb'⟩ := hs
      rw [stops_eq hd hl hl' hm hm' (.inr hb) (.inr hb')]
    | ok u =>
      rw [h] at hs
      obtain ⟨ds, hd, hm', hl'⟩ := hs
      rw [← ByteArray.append_empty (b := ds.utf8Encode)] at hd
      have := stops_eq hd hl hl' hm hm' (.inr hb) (.inl rfl)
      subst this
      exact absurd ((ByteArray.append_right_inj _).1 hd) hb.ne_empty

/-- `\r\n` is read as `\n`. A lone `\r`, a byte-order mark, a byte outside UTF-8 and a sequence
cut short are each found at their first byte, and a byte-order mark after the start is no fault of
the file's bytes. -/
example : [[0x61, 0x0D, 0x0A, 0x62], [0x61, 0x0D, 0x62], [0x61, 0x0D], [0xEF, 0xBB, 0xBF, 0x61],
      [0x61, 0xFF, 0x0D], [0xC3, 0xA9, 0xE2, 0x82], [0x61, 0xEF, 0xBB, 0xBF]].map
        (fun b => read ⟨b.toArray⟩)
    = [.ok ['a', '\n', 'b'], .error 1, .error 1, .error 0, .error 1, .error 2, .ok ['a', mark]] := by
  decide +kernel

end Stilt.Lexical.Source
