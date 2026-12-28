import Stilt.Library.Encoding.Utf8

/-!
# Where a text stops being UTF-8

`sequence` accepts exactly the UTF-8 of a scalar value, says `Truncated` exactly when the bytes
that are left begin one, and `Invalid` otherwise. So `from_utf8` accepts exactly the UTF-8 of
texts, and raises at the offset of the first sequence that no text holds (std.utf8-errors).
-/

namespace Stilt.Library.Encoding

/-- `sequence` accepts exactly the UTF-8 of a scalar value. -/
theorem sequence_ok {bytes : List Nat} {i n : Nat} (hi : i < bytes.length) :
    sequence bytes i = .ok n ↔
      ∃ c rest, Scalar c ∧ bytes.drop i = encode c ++ rest ∧ n = (encode c).length := by
  constructor
  · intro h
    cases hb : bytes.drop i with
    | nil => exact absurd (List.drop_eq_nil_iff.1 hb) (by omega)
    | cons first rest =>
      by_cases ha : first < 128
      · rw [sequence_ascii hb ha] at h
        cases h
        exact ⟨first, rest, .inl (by omega), by simp [encode, ha], by simp [encode, ha]⟩
      · by_cases hr : ∃ n low high, Row first n low high
        · obtain ⟨n', low, high, hr⟩ := hr
          rw [sequence_row hb hr] at h
          cases hf : follow i low high (n' - 1) rest with
          | error e => rw [hf] at h; cases h
          | ok u =>
            rw [hf] at h
            obtain rfl : n' = n := by simpa [Except.map] using h
            obtain ⟨h1, h2⟩ := follow_ok.1 hf
            obtain ⟨c, hc, he⟩ := encode_of_row hr (by simp; omega) h2
            refine ⟨c, rest.drop (n' - 1), hc, by simp [he], ?_⟩
            have : 2 ≤ n' := by unfold Row at hr; omega
            rw [he]; simp; omega
        · rw [sequence_other hb (by omega) (fun n low high h => hr ⟨n, low, high, h⟩)] at h
          cases h
  · rintro ⟨c, rest, hc, hb, rfl⟩
    by_cases ha : c < 128
    · rw [encode, ite_eq_left (by omega)] at hb ⊢
      rw [sequence_ascii hb ha]; rfl
    · obtain ⟨first, n, low, high, tail, hr, hl, ht, he⟩ := row_of_encode hc (by omega)
      rw [he] at hb ⊢
      rw [sequence_row (rest := tail ++ rest) hb hr,
        follow_ok.2 ⟨by simp; omega, by rw [← hl, List.take_left]; exact ht⟩]
      have : 2 ≤ n := by unfold Row at hr; omega
      simp only [Except.map, List.length_cons, Except.ok.injEq]; omega

/-- `sequence` says `Truncated` exactly when the bytes that are left begin the UTF-8 of a
scalar value and end before it does. -/
theorem sequence_truncated {bytes : List Nat} {i j : Nat} (hi : i < bytes.length) :
    sequence bytes i = .error (.truncated j) ↔
      j = i ∧ ∃ c more, Scalar c ∧ more ≠ [] ∧ encode c = bytes.drop i ++ more := by
  cases hb : bytes.drop i with
  | nil => exact absurd (List.drop_eq_nil_iff.1 hb) (by omega)
  | cons first rest =>
    by_cases ha : first < 128
    · rw [sequence_ascii hb ha]
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨-, c, more, hc, hm, he⟩
      by_cases h : c < 128
      · rw [encode, ite_eq_left (by omega)] at he
        simp at he; exact absurd he.2.2 hm
      · obtain ⟨first', n, low, high, tail, hr, -, -, he'⟩ := row_of_encode hc (by omega)
        rw [he'] at he
        have : first' = first := by simpa using congrArg List.head? he
        unfold Row at hr; omega
    · by_cases hr : ∃ n low high, Row first n low high
      · obtain ⟨n, low, high, hr⟩ := hr
        rw [sequence_row hb hr]
        constructor
        · intro h
          cases hf : follow i low high (n - 1) rest with
          | ok u => rw [hf] at h; cases h
          | error e =>
            rw [hf] at h; cases h
            obtain ⟨rfl, h1, h2⟩ := follow_truncated.1 hf
            obtain ⟨more, hm, hl, ht⟩ := tail_extend (by unfold Row at hr; omega) h2 h1
            obtain ⟨c, hc, he⟩ := encode_of_row hr hl ht
            exact ⟨rfl, c, more, hc, hm, by simpa using he⟩
        · rintro ⟨rfl, c, more, hc, hm, he⟩
          have h : ¬ c < 128 := by
            intro h
            rw [encode, ite_eq_left (by omega)] at he
            simp at he; omega
          obtain ⟨first', n', low', high', tail, hr', hl, ht, he'⟩ := row_of_encode hc (by omega)
          rw [he'] at he
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rfl, rfl, rfl⟩ := row_unique hr hr'
          have := List.length_pos_iff.2 hm
          rw [follow_truncated.2 ⟨rfl, by simp at hl; omega, tail_prefix ht⟩]; rfl
      · rw [sequence_other hb (by omega) (fun n low high h => hr ⟨n, low, high, h⟩)]
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨-, c, more, hc, hm, he⟩
        by_cases h : c < 128
        · rw [encode, ite_eq_left (by omega)] at he
          simp at he; omega
        · obtain ⟨first', n, low, high, tail, hr', -, -, he'⟩ := row_of_encode hc (by omega)
          rw [he'] at he
          have : first' = first := by simpa using congrArg List.head? he
          exact (hr ⟨n, low, high, this ▸ hr'⟩).elim

/-- Where `sequence` raises, it names the offset at which it reads. -/
theorem sequence_offset {bytes : List Nat} {i j : Nat} (hi : i < bytes.length)
    (h : sequence bytes i = .error (.invalid j)) : j = i := by
  cases hb : bytes.drop i with
  | nil => exact absurd (List.drop_eq_nil_iff.1 hb) (by omega)
  | cons first rest =>
    by_cases ha : first < 128
    · rw [sequence_ascii hb ha] at h; cases h
    · by_cases hr : ∃ n low high, Row first n low high
      · obtain ⟨n, low, high, hr⟩ := hr
        rw [sequence_row hb hr] at h
        cases hf : follow i low high (n - 1) rest with
        | ok u => rw [hf] at h; cases h
        | error e => rw [hf] at h; cases h; exact follow_invalid hf
      · rw [sequence_other hb (by omega) (fun n low high h => hr ⟨n, low, high, h⟩)] at h
        cases h; rfl

/-! ## The whole text -/

/-- The UTF-8 of a text, given as its scalar values. -/
def Text (cs : List Nat) : Prop := ∀ c ∈ cs, Scalar c

theorem encode_ne_nil (c : Nat) : encode c ≠ [] := by
  unfold encode; repeat' split
  all_goals simp

section
variable {bytes : List Nat} {b : Nat → Nat → Except Utf8Error (ForInStep Nat)}
  (h : ∀ x i, b x i = if i ≥ bytes.length then .ok (.done i) else
    (sequence bytes i).map fun n => .yield (i + n))

include h

/-- The loop passes over the UTF-8 of a text. -/
theorem loop_reach (cs : List Nat) (ht : Text cs) (l : List Nat) (i : Nat) (rest : List Nat)
    (hb : bytes.drop i = cs.flatMap encode ++ rest) (hl : bytes.length - i ≤ l.length) :
    ∃ l' : List Nat, bytes.length - (i + (cs.flatMap encode).length) ≤ l'.length ∧
      forIn l i b = forIn l' (i + (cs.flatMap encode).length) b := by
  induction cs generalizing l i with
  | nil => exact ⟨l, by simpa using hl, by simp⟩
  | cons c cs ih =>
    have hc := ht c (by simp)
    have hn := List.length_pos_iff.2 (encode_ne_nil c)
    rw [List.flatMap_cons, List.append_assoc] at hb
    have hi : i < bytes.length := by
      rcases Nat.lt_or_ge i bytes.length with h | h
      · exact h
      · rw [List.drop_eq_nil_iff.2 h] at hb
        exact absurd (List.append_eq_nil_iff.1 hb.symm).1 (encode_ne_nil c)
    cases l with
    | nil => simp at hl; omega
    | cons x l =>
      have hs := (sequence_ok hi).2 ⟨c, _, hc, hb, rfl⟩
      have hd : bytes.drop (i + (encode c).length) = cs.flatMap encode ++ rest := by
        rw [← List.drop_drop, hb, List.drop_left]
      obtain ⟨l', h1, h2⟩ := ih (fun c hc => ht c (by simp [hc])) l (i + (encode c).length) hd
        (by simp at hl; omega)
      refine ⟨l', by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.forIn_cons, h, hs]
      rw [ite_eq_right (by omega), List.flatMap_cons, List.length_append, ← Nat.add_assoc, ← h2]
      rfl

/-- The loop ends at the end of the bytes, or at the first sequence that `sequence` rejects. -/
theorem loop_end (l : List Nat) (i : Nat) (hl : bytes.length - i ≤ l.length) :
    ∃ cs rest, Text cs ∧ bytes.drop i = cs.flatMap encode ++ rest ∧
      (rest = [] ∧ (∃ r, forIn l i b = .ok r) ∨
        rest ≠ [] ∧ ∃ e, forIn l i b = .error e ∧
          sequence bytes (i + (cs.flatMap encode).length) = .error e) := by
  induction l generalizing i with
  | nil =>
    exact ⟨[], [], by simp [Text], List.drop_eq_nil_iff.2 (by simp at hl; omega),
      .inl ⟨rfl, _, rfl⟩⟩
  | cons x l ih =>
    simp only [List.forIn_cons, h]
    by_cases hi : i ≥ bytes.length
    · refine ⟨[], [], by simp [Text], List.drop_eq_nil_iff.2 hi, .inl ⟨rfl, i, ?_⟩⟩
      rw [ite_eq_left hi]; rfl
    · rw [ite_eq_right hi]
      cases hs : sequence bytes i with
      | error e =>
        refine ⟨[], bytes.drop i, by simp [Text], rfl, .inr ⟨?_, e, rfl, by simpa using hs⟩⟩
        rw [ne_eq, List.drop_eq_nil_iff]; omega
      | ok n =>
        obtain ⟨c, rest, hc, hb, rfl⟩ := (sequence_ok (by omega)).1 hs
        have hn := List.length_pos_iff.2 (encode_ne_nil c)
        obtain ⟨cs, rest', ht, hd, he⟩ := ih (i + (encode c).length) (by simp at hl; omega)
        refine ⟨c :: cs, rest', ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hc
          · exact ht a ha
        · rw [← List.drop_drop, hb, List.drop_left] at hd
          rw [hb, hd, List.flatMap_cons, List.append_assoc]
        · rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]; exact he

end

theorem fromUtf8_loop (bytes : List Nat) :
    ∃ b : Nat → Nat → Except Utf8Error (ForInStep Nat),
      (∀ x i, b x i = if i ≥ bytes.length then .ok (.done i) else
        (sequence bytes i).map fun n => .yield (i + n)) ∧
      fromUtf8 bytes = (forIn (List.range bytes.length) 0 b).map fun _ => () := by
  refine ⟨_, fun x i => ?_, rfl⟩
  by_cases hi : i ≥ bytes.length
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]; cases sequence bytes i <;> rfl

/-- `from_utf8` raises nothing exactly when the bytes are the UTF-8 of a text (std.utf8-errors). -/
theorem fromUtf8_ok {bytes : List Nat} :
    fromUtf8 bytes = .ok () ↔ ∃ cs, Text cs ∧ bytes = cs.flatMap encode := by
  obtain ⟨b, h, hf⟩ := fromUtf8_loop bytes
  rw [hf]
  constructor
  · intro hr
    obtain ⟨cs, rest, ht, hd, he⟩ := loop_end h (List.range bytes.length) 0 (by simp)
    rcases he with ⟨rfl, -⟩ | ⟨-, e, he, -⟩
    · exact ⟨cs, ht, by simpa using hd⟩
    · rw [he] at hr; cases hr
  · rintro ⟨cs, ht, hb⟩
    obtain ⟨l', h1, h2⟩ := loop_reach h cs ht (List.range bytes.length) 0 [] (by simpa using hb)
      (by simp)
    rw [h2]
    cases l' with
    | nil => rfl
    | cons x l' =>
      simp only [List.forIn_cons, h]
      have he : 0 + (cs.flatMap encode).length = bytes.length := by rw [Nat.zero_add, hb]
      rw [he, ite_eq_left (Nat.le_refl _)]; rfl

/-- `from_utf8` raises at the first sequence that `sequence` rejects, after the UTF-8 of a text
(std.utf8-errors). -/
theorem fromUtf8_error {bytes : List Nat} {e : Utf8Error} :
    fromUtf8 bytes = .error e ↔ ∃ cs rest, Text cs ∧ rest ≠ [] ∧ bytes = cs.flatMap encode ++ rest ∧
      sequence bytes (cs.flatMap encode).length = .error e := by
  obtain ⟨b, h, hf⟩ := fromUtf8_loop bytes
  rw [hf]
  constructor
  · intro hr
    obtain ⟨cs, rest, ht, hd, he⟩ := loop_end h (List.range bytes.length) 0 (by simp)
    rcases he with ⟨-, r, he⟩ | ⟨hn, e', he, hs⟩
    · rw [he] at hr; cases hr
    · rw [he] at hr; cases hr
      exact ⟨cs, rest, ht, hn, by simpa using hd, by simpa using hs⟩
  · rintro ⟨cs, rest, ht, hn, hb, hs⟩
    obtain ⟨l', h1, h2⟩ := loop_reach h cs ht (List.range bytes.length) 0 rest (by simpa using hb)
      (by simp)
    have := List.length_pos_iff.2 hn
    have hl := congrArg List.length hb
    rw [List.length_append] at hl
    rw [h2]
    cases l' with
    | nil => exact absurd h1 (by rw [List.length_nil]; omega)
    | cons x l' =>
      simp only [List.forIn_cons, h]
      rw [Nat.zero_add, ite_eq_right (by omega), hs]; rfl

/-- `Truncated(i)`: the bytes hold a text up to `i`, and from there the first bytes of a
sequence, which other bytes would make whole (std.utf8-errors). -/
theorem fromUtf8_truncated {bytes : List Nat} {i : Nat} :
    fromUtf8 bytes = .error (.truncated i) ↔ ∃ cs tail c more, Text cs ∧ tail ≠ [] ∧
      bytes = cs.flatMap encode ++ tail ∧ i = (cs.flatMap encode).length ∧
      Scalar c ∧ more ≠ [] ∧ encode c = tail ++ more := by
  rw [fromUtf8_error]
  constructor
  · rintro ⟨cs, tail, ht, hn, rfl, hs⟩
    have := List.length_pos_iff.2 hn
    have hi : (cs.flatMap encode).length < (cs.flatMap encode ++ tail).length := by
      rw [List.length_append]; omega
    rw [sequence_truncated hi, List.drop_left] at hs
    obtain ⟨rfl, c, more, hc, hm, he⟩ := hs
    exact ⟨cs, tail, c, more, ht, hn, rfl, rfl, hc, hm, he⟩
  · rintro ⟨cs, tail, c, more, ht, hn, rfl, rfl, hc, hm, he⟩
    have := List.length_pos_iff.2 hn
    have hi : (cs.flatMap encode).length < (cs.flatMap encode ++ tail).length := by
      rw [List.length_append]; omega
    refine ⟨cs, tail, ht, hn, rfl, ?_⟩
    rw [sequence_truncated hi, List.drop_left]
    exact ⟨rfl, c, more, hc, hm, he⟩

/-- `Invalid(i)`: the bytes hold a text up to `i`, and what follows neither starts with the
UTF-8 of a scalar value nor begins one (std.utf8-errors). -/
theorem fromUtf8_invalid {bytes : List Nat} {i : Nat} :
    fromUtf8 bytes = .error (.invalid i) ↔ ∃ cs tail, Text cs ∧ tail ≠ [] ∧
      bytes = cs.flatMap encode ++ tail ∧ i = (cs.flatMap encode).length ∧
      (∀ c rest, Scalar c → tail ≠ encode c ++ rest) ∧
      ∀ c more, Scalar c → more ≠ [] → encode c ≠ tail ++ more := by
  rw [fromUtf8_error]
  constructor
  · rintro ⟨cs, tail, ht, hn, rfl, hs⟩
    have hp := List.length_pos_iff.2 hn
    have hi : (cs.flatMap encode).length < (cs.flatMap encode ++ tail).length := by
      rw [List.length_append]; omega
    refine ⟨cs, tail, ht, hn, rfl, sequence_offset hi hs, fun c rest hc he => ?_,
      fun c more hc hm he => ?_⟩
    · rw [(sequence_ok hi).2 ⟨c, rest, hc, by rw [List.drop_left, he], rfl⟩] at hs; cases hs
    · rw [(sequence_truncated hi).2 ⟨rfl, c, more, hc, hm, by rw [List.drop_left, he]⟩] at hs
      cases hs
  · rintro ⟨cs, tail, ht, hn, rfl, rfl, h1, h2⟩
    have hp := List.length_pos_iff.2 hn
    have hi : (cs.flatMap encode).length < (cs.flatMap encode ++ tail).length := by
      rw [List.length_append]; omega
    refine ⟨cs, tail, ht, hn, rfl, ?_⟩
    cases hs : sequence (cs.flatMap encode ++ tail) (cs.flatMap encode).length with
    | ok n =>
      obtain ⟨c, rest, hc, he, -⟩ := (sequence_ok hi).1 hs
      rw [List.drop_left] at he; exact absurd he (h1 c rest hc)
    | error e =>
      cases e with
      | invalid j => rw [sequence_offset hi hs]
      | truncated j =>
        obtain ⟨-, c, more, hc, hm, he⟩ := (sequence_truncated hi).1 hs
        rw [List.drop_left] at he; exact absurd he (h2 c more hc hm)

/-- The bytes that a Lean string holds are the UTF-8 of a text, so `from_utf8` accepts the
bytes of every string. -/
theorem fromUtf8_string (s : List Char) :
    fromUtf8 (s.flatMap fun c => (String.utf8EncodeChar c).map UInt8.toNat) = .ok () := by
  refine fromUtf8_ok.2 ⟨s.map Char.toNat, ?_, ?_⟩
  · intro c hc
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
    have := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    have hc : c.toNat = c.val.toNat := rfl
    unfold Scalar; omega
  · simp only [encode_char, List.flatMap_map]

/-- The examples of the source, and the overlong forms, surrogates and values above
`0x10FFFF`, invalid at their first byte. -/
example : fromUtf8 [104, 195, 169] = .ok () ∧ fromUtf8 [104, 255, 105] = .error (.invalid 1) ∧
    fromUtf8 [104, 195] = .error (.truncated 1) ∧ fromUtf8 [237, 160, 128] = .error (.invalid 0) ∧
    fromUtf8 [65, 192, 128] = .error (.invalid 1) ∧ fromUtf8 [224, 128] = .error (.invalid 0) ∧
    fromUtf8 [244, 144, 128, 128] = .error (.invalid 0) ∧
    fromUtf8 [240, 159, 146] = .error (.truncated 0) := by decide

end Stilt.Library.Encoding
