import Stilt.Lexical.Longest

/-!
# Number literals are read by maximal munch

`readNumber` gives the longest number literal that a text begins with, unless a
letter, a digit or `_` follows it directly. Otherwise it gives the character at which
the literal breaks its grammar.
-/

namespace Stilt.Lexical

/-- `w`, which begins a text that goes on with `r`, is the longest number literal that does. -/
def LongestNumber (k : NumberKind) (w r : Text) : Prop :=
  IsNumber k w ∧ ∀ k' v, IsNumber k' v → v <+: w ++ r → v.length ≤ w.length

theorem IsNumber.head_digit {k : NumberKind} {w : Text} (h : IsNumber k w) :
    ∃ c v, w = c :: v ∧ c.isDigit := by
  cases h with
  | decimal h => exact h.head_digit
  | based _ _ => exact ⟨_, _, rfl, by decide⟩
  | fraction h _ => obtain ⟨c, v, rfl, hc⟩ := h.head_digit; exact ⟨c, _, rfl, hc⟩
  | exponent h _ => obtain ⟨c, v, rfl, hc⟩ := h.head_digit; exact ⟨c, _, rfl, hc⟩
  | both h _ _ => obtain ⟨c, v, rfl, hc⟩ := h.head_digit; exact ⟨c, _, rfl, hc⟩

/-- Where a base's prefix begins a text that a decimal integer begins, the integer is `0`. -/
theorem basePrefix_decimal {i r : Text} {d : Char → Bool} (hi : Decimal i)
    (h : basePrefix (i ++ r) = some d) :
    i = ['0'] ∧ ∃ p v, r = p :: v ∧ baseOf p = some d := by
  rcases hi with rfl | ⟨hi, h0⟩
  · unfold basePrefix at h
    split at h
    · rename_i heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, _, _, heq, h⟩
    · cases h
  · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hi.ne_nil
    unfold basePrefix at h
    split at h
    · simp_all
    · cases h

theorem basePrefix_fraction {i r : Text} (hi : Decimal i) : basePrefix (i ++ '.' :: r) = none := by
  cases h : basePrefix (i ++ '.' :: r) with
  | none => rfl
  | some d =>
    obtain ⟨_, p, v, hr, hp⟩ := basePrefix_decimal hi h
    cases hr
    exact absurd rfl (baseOf_ne hp).1

theorem basePrefix_exponent {i e r : Text} (hi : Decimal i) (he : Exponent e) :
    basePrefix (i ++ (e ++ r)) = none := by
  cases h : basePrefix (i ++ (e ++ r)) with
  | none => rfl
  | some d =>
    obtain ⟨_, p, v, hr, hp⟩ := basePrefix_decimal hi h
    obtain ⟨m, v', hv, hm⟩ := he.head r
    rw [hv] at hr
    cases hr
    have := baseOf_ne hp
    rcases hm with rfl | rfl
    · exact absurd rfl this.2.1
    · exact absurd rfl this.2.2.1

/-- A literal is an integer or a float, never both. -/
theorem number_kind {k : NumberKind} {w : Text} (h : IsNumber k w) : (number w).1 = k := by
  cases h with
  | decimal h =>
    have hd := decimal_append (r := []) h rfl
    rw [List.append_nil] at hd
    unfold number
    split
    · rfl
    · simp [hd, fraction, exponent]
  | based hp h => simp [number, basePrefix, hp]
  | @fraction i f hi hf =>
    have hd : decimal (i ++ '.' :: f) = i.length := decimal_append hi (by simp)
    have := fraction_max (r := []) hf
    rw [List.append_nil] at this
    simp only [number, basePrefix_fraction hi, hd, List.drop_left]
    rw [ite_eq_right (by omega)]
  | @exponent i e hi he =>
    have hd : decimal (i ++ e) = i.length := by
      have := startsWith_exponent (r := []) he
      rw [List.append_nil] at this
      exact decimal_append hi this
    have hb := basePrefix_exponent (r := []) hi he
    have hf := fraction_exponent (r := []) he
    have hm := exponent_max he (List.prefix_refl e)
    have hpos : 0 < e.length := by cases he <;> simp
    rw [List.append_nil] at hb hf
    simp only [number, hb, hd, List.drop_left, hf, Nat.add_zero, Nat.zero_add]
    rw [ite_eq_right (by omega)]
  | @both i f e hi hf he =>
    have hd : decimal (i ++ '.' :: (f ++ e)) = i.length := decimal_append hi (by simp)
    have := fraction_max (r := e) hf
    simp only [number, basePrefix_fraction hi, hd, List.drop_left]
    rw [ite_eq_right (by omega)]

theorem isWordChar_base {p : Char} {d : Char → Bool} (h : baseOf p = some d) :
    isWordChar p := by
  unfold baseOf at h
  repeat' split at h
  all_goals first | (subst_vars; decide) | cases h

theorem scanNumber_eq_ok {cs : Text} (hd : startsWith Char.isDigit cs) {k : NumberKind}
    {n : Nat} : scanNumber cs = .ok (k, n) ↔
      ∃ w r, cs = w ++ r ∧ w.length = n ∧ LongestNumber k w r
        ∧ startsWith isWordChar r = false := by
  constructor
  · intro h
    unfold scanNumber at h
    simp only at h
    split at h
    · cases h
    · rename_i hb
      split at h
      · cases h
      · rename_i hr
        simp only [Except.ok.injEq] at h
        have hk : (number cs).1 = k := congrArg Prod.fst h
        have hn : (number cs).2 = n := congrArg Prod.snd h
        have hi := number_isNumber hd hb
        have hl := number_le cs hd
        rw [hk, hn] at hi
        rw [hn] at hr hl
        refine ⟨cs.take n, cs.drop n, (List.take_append_drop n cs).symm, by simp [hl], ⟨hi, ?_⟩,
          by simpa using hr⟩
        intro k' v hv hp
        rw [List.take_append_drop] at hp
        have := number_max hv hp
        simp only [List.length_take]
        omega
  · rintro ⟨w, r, rfl, rfl, ⟨hw, hm⟩, hr⟩
    have h₁ := number_max hw (List.prefix_append w r)
    have hb : ¬ ((basePrefix (w ++ r)).isSome ∧ (number (w ++ r)).2 = 2) := by
      rintro ⟨hb, h2⟩
      obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.1 hb
      cases hw with
      | based hq hw =>
        simp only [List.cons_append, basePrefix] at hd'
        rw [hd'] at hq
        cases hq
        have := hw.length_pos
        simp only [h2, List.length_cons] at h₁
        omega
      | decimal hw =>
        obtain ⟨_, p, v, rfl, hp⟩ := basePrefix_decimal hw hd'
        simp [isWordChar_base hp] at hr
      | fraction hi _ =>
        rw [List.append_assoc] at hd'
        rw [List.cons_append, basePrefix_fraction hi] at hd'
        cases hd'
      | exponent hi he =>
        rw [List.append_assoc, basePrefix_exponent hi he] at hd'
        cases hd'
      | both hi _ _ =>
        rw [List.append_assoc] at hd'
        rw [List.cons_append, basePrefix_fraction hi] at hd'
        cases hd'
    have hi := number_isNumber hd hb
    have h₂ := hm _ _ hi (List.take_prefix _ _)
    rw [List.length_take, Nat.min_eq_left (number_le _ hd)] at h₂
    have hn : (number (w ++ r)).2 = w.length := Nat.le_antisymm h₂ h₁
    have hk : (number (w ++ r)).1 = k := by
      rw [hn, List.take_left] at hi
      rw [← number_kind hi, number_kind hw]
    unfold scanNumber
    simp only
    rw [ite_eq_right hb, hn, List.drop_left, hr, ← hk, ← hn]
    simp

/-- The literal that a leading zero begins ends after it, before a digit or a `_`. -/
theorem scanNumber_leadingZero {cs : Text} (h : leadingZero cs) : scanNumber cs = .error 1 := by
  unfold leadingZero at h
  split at h
  · rename_i c r
    have hb : baseOf c = none := by
      cases hb : baseOf c with
      | none => rfl
      | some d =>
        have := baseOf_ne hb
        simp [this.2.2.2.1, this.2.2.2.2] at h
    have hf : fraction (c :: r) = 0 := by
      unfold fraction
      split
      · rename_i heq
        cases heq
        simp at h
      · rfl
    have he : exponent (c :: r) = 0 := by
      have : ¬ (c = 'e' ∨ c = 'E') := by rintro (rfl | rfl) <;> simp at h
      unfold exponent
      split
      · rename_i heq
        cases heq
        simp [this]
      · rfl
    have hw : isWordChar c := by
      simp only [isWordChar, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl (.inr h)
      · exact .inr h
    simp [scanNumber, number, basePrefix, hb, decimal, hf, he, hw]
  · cases h

/-- A number is read exactly when the longest literal that begins the text has no letter, digit
or `_` after it. Otherwise it is malformed: `10u8`, `1e`, `0b102`, `007` and `2.5f`
(lexical.integer-literals, lexical.float-literals). -/
theorem readNumber_eq_ok {cs : Text} (hd : startsWith Char.isDigit cs) {k : NumberKind}
    {n : Nat} : readNumber cs = .ok (k, n) ↔
      ∃ w r, cs = w ++ r ∧ w.length = n ∧ LongestNumber k w r
        ∧ startsWith isWordChar r = false := by
  rw [← scanNumber_eq_ok hd, readNumber]
  split
  · rename_i h
    simp [scanNumber_leadingZero h]
  · rfl

theorem readIndex_eq_ok {cs : Text} (hd : startsWith Char.isDigit cs) {n : Nat} :
    readIndex cs = .ok n ↔ ∃ w r, cs = w ++ r ∧ w.length = n ∧ Decimal w
      ∧ startsWith isWordChar r = false := by
  constructor
  · intro h
    unfold readIndex at h
    repeat' split at h
    · cases h
    · cases h
    · rename_i hr
      cases h
      exact ⟨cs.take (decimal cs), cs.drop (decimal cs), (List.take_append_drop _ cs).symm,
        by simp [decimal_le], decimal_take hd, by simpa using hr⟩
  · rintro ⟨w, r, rfl, rfl, hw, hr⟩
    have : decimal (w ++ r) = w.length := by
      refine decimal_append hw ?_
      cases r with
      | nil => rfl
      | cons c r =>
        simp only [startsWith_cons, isWordChar, Bool.or_eq_false_iff] at hr ⊢
        exact ⟨hr.1.2, hr.2⟩
    have hz : leadingZero (w ++ r) = false := by
      cases hz : leadingZero (w ++ r) with
      | false => rfl
      | true =>
        unfold leadingZero at hz
        split at hz
        · rename_i heq
          rw [heq] at this
          have hl : w.length = 1 := this.symm
          obtain ⟨c, v, rfl, _⟩ := hw.head_digit
          cases v with
          | nil =>
            cases heq
            simp only [startsWith_cons, isWordChar, Bool.or_eq_false_iff] at hr
            simp [hr.1.2, hr.2] at hz
          | cons _ _ => simp at hl
        · cases hz
    simp [readIndex, hz, this, hr]

/-- What a number literal is read up to before it is malformed: a literal, or a base's prefix. -/
def Begun (w : Text) : Prop :=
  (∃ k, IsNumber k w) ∨ ∃ p d, baseOf p = some d ∧ w = ['0', p]

/-- The longest literal or base's prefix that begins a text ends at the character `i`, and it is a
prefix with no digit after it, or a letter, a digit or `_` follows it. -/
def EndsBadly (cs : Text) (i : Nat) : Prop :=
  ∃ w r, cs = w ++ r ∧ w.length = i ∧ Begun w ∧ (∀ v, Begun v → v <+: cs → v.length ≤ i)
    ∧ ((∀ k, ¬ IsNumber k w) ∨ startsWith isWordChar r)

theorem basePrefix_isSome {cs : Text} {p : Char} {d : Char → Bool} (hp : baseOf p = some d)
    (h : ['0', p] <+: cs) : (basePrefix cs).isSome ∧ 2 ≤ (number cs).2 := by
  obtain ⟨r, rfl⟩ := h
  simp [number, basePrefix, hp]

theorem not_number_prefix {p : Char} {d : Char → Bool} (hp : baseOf p = some d) (k : NumberKind) :
    ¬ IsNumber k ['0', p] := by
  intro h
  have hw := isWordChar_base hp
  have := (scanNumber_eq_ok (cs := ['0', p]) (k := k) (n := 2) rfl).2
    ⟨['0', p], [], rfl, rfl, ⟨h, fun _ v _ hv => by simpa using hv.length_le⟩, rfl⟩
  have h2 : (number ['0', p]).2 = 2 := by simp [number, basePrefix, hp, digits]
  simp [scanNumber, basePrefix, hp, h2] at this

theorem EndsBadly.unique {cs : Text} {i j : Nat} (hi : EndsBadly cs i) (hj : EndsBadly cs j) :
    i = j := by
  obtain ⟨w, r, hw, rfl, hb, hm, _⟩ := hi
  obtain ⟨w', r', hw', rfl, hb', hm', _⟩ := hj
  exact Nat.le_antisymm (hm' w hb (hw ▸ List.prefix_append w r))
    (hm w' hb' (hw' ▸ List.prefix_append w' r'))

theorem scanNumber_eq_error {cs : Text} (hd : startsWith Char.isDigit cs) {i : Nat} :
    scanNumber cs = .error i ↔ EndsBadly cs i := by
  have sound : ∀ i, scanNumber cs = .error i → EndsBadly cs i := by
    intro i h
    have max : ∀ v, Begun v → v <+: cs → v.length ≤ (number cs).2 := by
      rintro v (⟨k, hv⟩ | ⟨p, d, hp, rfl⟩) hpre
      · exact number_max hv hpre
      · exact (basePrefix_isSome hp hpre).2
    unfold scanNumber at h
    simp only at h
    split at h
    · rename_i hb
      cases h
      rw [hb.2] at max
      obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.1 hb.1
      unfold basePrefix at hd'
      split at hd'
      · rename_i p r
        exact ⟨['0', p], r, rfl, rfl, .inr ⟨p, d, hd', rfl⟩, max,
          .inl (not_number_prefix hd')⟩
      · cases hd'
    · rename_i hb
      split at h
      · rename_i hr
        cases h
        exact ⟨_, _, (List.take_append_drop _ cs).symm, by simp [number_le cs hd],
          .inl ⟨_, number_isNumber hd hb⟩, max, .inr hr⟩
      · cases h
  refine ⟨sound i, fun hb => ?_⟩
  cases h : scanNumber cs with
  | error j => rw [hb.unique (sound j h)]
  | ok q =>
      exfalso
      obtain ⟨w, r, rfl, rfl, hw, hm, hr⟩ := hb
      obtain ⟨k, n⟩ := q
      obtain ⟨w', r', he, rfl, ⟨hw', hm'⟩, hr'⟩ := (scanNumber_eq_ok hd).1 h
      have hle := hm w' (.inl ⟨k, hw'⟩) (he ▸ List.prefix_append w' r')
      rcases hw with ⟨j, hw⟩ | ⟨p, d, hp, rfl⟩
      · have hlen := hm' _ w hw (he ▸ List.prefix_append w r)
        obtain ⟨rfl, rfl⟩ := List.append_inj he (by omega)
        rcases hr with hr | hr
        · exact hr j hw
        · rw [hr'] at hr
          cases hr
      · obtain ⟨c, v, rfl, _⟩ := hw'.head_digit
        cases v with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
          rw [← he.2] at hr'
          simp [isWordChar_base hp] at hr'
        | cons c' v =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, List.length_cons,
            List.length_nil] at he hle
          have : v = [] := List.length_eq_zero_iff.1 (by omega)
          subst this
          rw [← he.1, ← he.2.1] at hw'
          exact not_number_prefix hp k hw'

/-- A number literal breaks its grammar at the character `i`: at its leading zero, or else where the
longest literal or base's prefix that begins it ends badly (lexical.integer-literals, and the span
of E0004 in the registry of errors). -/
def BreaksAt (cs : Text) (i : Nat) : Prop :=
  if leadingZero cs then i = 0 else EndsBadly cs i

/-- Where a malformed number is reported, E0004, is where it breaks its grammar. -/
theorem readNumber_eq_error {cs : Text} (hd : startsWith Char.isDigit cs) {i : Nat} :
    readNumber cs = .error i ↔ BreaksAt cs i := by
  unfold readNumber BreaksAt
  split
  · simp [eq_comm]
  · exact scanNumber_eq_error hd

/-- Each form of the chapter, and where each malformed literal breaks its grammar. -/
example : readNumber (text% "12_000+1") = .ok (.int, 6) ∧ readNumber (text% "0xFf_0") = .ok (.int, 6)
    ∧ readNumber (text% "0..n") = .ok (.int, 1) ∧ readNumber (text% "0.5") = .ok (.float, 3)
    ∧ readNumber (text% "1e-05)") = .ok (.float, 5) ∧ readNumber (text% "1.") = .ok (.int, 1)
    ∧ [text% "10u8", text% "1e", text% "0b102", text% "0o8", text% "007", text% "00.5", text% "1__0",
      text% "0x", text% "2.5f", text% "1e1_0"].map readNumber
      = [.error 2, .error 1, .error 4, .error 2, .error 0, .error 0, .error 1, .error 2, .error 3,
        .error 3] ∧ readIndex (text% "0.1") = .ok 1 ∧ readIndex (text% "1e3") = .error 1
    ∧ readIndex (text% "01") = .error 0 := by decide +kernel

end Stilt.Lexical
