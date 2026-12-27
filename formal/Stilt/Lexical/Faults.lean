import Stilt.Lexical.Agreement

/-!
# Lexical errors

`Faulty` says where and how a text breaks the rules of the lexer, one error of the
chapter at a time. `next_eq_error` shows that the lexer reports exactly these, and
`lex_eq` that a text is either read to its end or has one first error.
-/

namespace Stilt.Lexical

/-- A string literal's text begins after `c`: its `"`, or the `}` that ends one of its
interpolations. -/
def InString (s : State) (c : Char) : Prop := c = '"' ∨ s.atInterpolation ∧ c = '}'

/-- The rules that a text breaks. The unterminated literal that is reported is the first that the
line leaves open: the one of the outermost interpolation, or the one that begins here. -/
inductive Faulty : State → Text → Fault → Prop where
  /-- A character that is neither whitespace nor part of a token (lexical.whitespace). -/
  | unexpected {s : State} {c : Char} {r : Text} : c ∉ [' ', '\t', '\n', '"'] →
      ¬ isWordStart c → ¬ c.isDigit → (∀ p : Punct, ¬ p.text <+: c :: r) →
      Faulty s (c :: r) ⟨.unexpectedCharacter, s.offset⟩
  /-- An identifier with no letter (lexical.case). -/
  | noLetter {s : State} {w r : Text} : IsWord w → startsWith isWordChar r = false → w ≠ ['_'] →
      (∀ c ∈ w, ¬ c.isAlpha) → Faulty s (w ++ r) ⟨.noLetter, s.offset⟩
  /-- A number literal that breaks its grammar (lexical.integer-literals). -/
  | number {s : State} {cs : Text} {i : Nat} : startsWith Char.isDigit cs → s.afterDot = false →
      BreaksAt cs i → Faulty s cs ⟨.malformedNumber, s.offset + i⟩
  /-- After a `.`, a leading zero (lexical.digits-after-dot). -/
  | leadingZero {s : State} {cs : Text} : s.afterDot → leadingZero cs →
      Faulty s cs ⟨.malformedNumber, s.offset⟩
  /-- After a `.`, a decimal integer that a letter, a digit or `_` follows. -/
  | index {s : State} {w r : Text} : s.afterDot → leadingZero (w ++ r) = false → Decimal w →
      (∀ v, Decimal v → v <+: w ++ r → v.length ≤ w.length) → startsWith isWordChar r →
      Faulty s (w ++ r) ⟨.malformedNumber, s.offset + w.length⟩
  /-- An invalid escape, `{{` among them, at its first character (lexical.escapes). -/
  | escape {s : State} {c : Char} {w t r : Text} : InString s c → Body w t →
      StopsAt .badEscape r ∨ StopsAt .doubleBrace r →
      Faulty s (c :: w ++ r) ⟨.invalidEscape, s.offset + w.length + 1⟩
  /-- A string literal that its line leaves open in its text (lexical.string-literals). -/
  | openText {s : State} {c : Char} {w t r : Text} : InString s c → Body w t → EndsLine r →
      Faulty s (c :: w ++ r) ⟨.unterminatedString, s.firstQuote s.offset⟩
  /-- A string literal that its line leaves open in an interpolation. -/
  | openCode {s : State} {r : Text} : s.opened ≠ [] → EndsLine r →
      Faulty s r ⟨.unterminatedString, s.firstQuote s.offset⟩
  /-- A string literal that its line leaves open in a format spec. -/
  | openSpec {s : State} {w r : Text} : s.atInterpolation → (∀ c ∈ w, isSpecChar c) →
      EndsLine r → Faulty s (':' :: w ++ r) ⟨.unterminatedString, s.firstQuote s.offset⟩
  /-- A malformed format spec, at its `:` (lexical.format-specs). -/
  | spec {s : State} {w r : Text} : s.atInterpolation → (∀ c ∈ w, isSpecChar c) →
      r.head? = some '}' → (∀ spec : Spec, spec.Valid → spec.text ≠ w) →
      Faulty s (':' :: w ++ r) ⟨.malformedSpec, s.offset⟩

theorem wordTok_eq_none {w : Text} :
    wordTok w = none ↔ w ≠ ['_'] ∧ ∀ c ∈ w, ¬ c.isAlpha := by
  have key : wordTok w = none ↔ Word.of w = .noLetter := by
    unfold wordTok
    cases Word.of w <;> simp
  rw [key, Word.of_noLetter, and_comm]
  simp

theorem readIndex_eq_error {cs : Text} {i : Nat} (h : readIndex cs = .error i) :
    leadingZero cs ∧ i = 0
      ∨ leadingZero cs = false ∧ i = decimal cs ∧ startsWith isWordChar (cs.drop i) := by
  unfold readIndex at h
  split at h
  · cases h
    exact .inl ⟨‹_›, rfl⟩
  · rename_i hz
    split at h
    · cases h
      exact .inr ⟨by simpa using hz, rfl, ‹_›⟩
    · cases h

theorem readString_error {s : State} {first : Bool} {q : Nat} {c : Char} {cs : Text} {f : Fault}
    (h : readString s first q c cs = .error f) : ∃ w t r, cs = w ++ r ∧ Body w t
      ∧ ((StopsAt .badEscape r ∨ StopsAt .doubleBrace r)
          ∧ f = ⟨.invalidEscape, s.offset + w.length + 1⟩
        ∨ EndsLine r ∧ f = ⟨.unterminatedString, s.firstQuote q⟩) := by
  obtain ⟨w, r, hcs, hlen, hw, hs⟩ := scan_spec cs
  unfold readString at h
  simp only [← hlen] at h
  refine ⟨w, _, r, hcs, hw, ?_⟩
  split at h
  · cases h
  · cases h
  · rename_i hq
    rw [hq] at hs
    cases h
    exact .inl ⟨.inr hs, rfl⟩
  · rename_i hq
    rw [hq] at hs
    cases h
    exact .inl ⟨.inl hs, rfl⟩
  · rename_i hq
    rw [hq] at hs
    cases h
    exact .inr ⟨hs, rfl⟩

theorem firstQuote_inner {s : State} {i : Interpolation} {is : List Interpolation}
    (h : s.opened = i :: is) :
    State.firstQuote { s with opened := is } i.quote = s.firstQuote s.offset := by
  unfold State.firstQuote
  rw [h]
  cases is with
  | nil => rfl
  | cons j is => simp [List.getLast?_cons]

theorem firstQuote_eq {s : State} (h : s.opened ≠ []) (q q' : Nat) :
    s.firstQuote q = s.firstQuote q' := by
  unfold State.firstQuote
  cases hl : s.opened.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h
  | some i => rfl

/-- What the lexer reports breaks a rule there. -/
theorem next_error_sound {s : State} {c : Char} {cs : Text} {f : Fault}
    (h : next s c cs = .error f) : Faulty s (c :: cs) f := by
  unfold next at h
  split at h
  · cases h
  rename_i hblank
  split at h
  · rename_i hc
    subst hc
    split at h
    · cases h
    · cases h
      exact .openCode ‹_› (.inr ⟨cs, rfl⟩)
  rename_i hnl
  split at h
  · cases h
  split at h
  · rename_i hc
    unfold readWord at h
    simp only at h
    split at h
    · cases h
    · rename_i hn
      cases h
      have hw := isWord_takeWhile (cs := cs) hc
      have := wordTok_eq_none.1 hn
      have hf := Faulty.noLetter (s := s) hw (startsWith_dropWhile isWordChar (c :: cs)) this.1 this.2
      rwa [List.takeWhile_append_dropWhile] at hf
  rename_i hword
  split at h
  · rename_i hc
    have hd : startsWith Char.isDigit (c :: cs) := hc
    unfold readDigits at h
    split at h
    · rename_i ha
      split at h
      · cases h
      · rename_i i hi
        cases h
        obtain ⟨hz, rfl⟩ | ⟨hz, rfl, hr⟩ := readIndex_eq_error hi
        · exact .leadingZero ha hz
        have hlen : ((c :: cs).take (decimal (c :: cs))).length = decimal (c :: cs) := by
          rw [List.length_take, Nat.min_eq_left (decimal_le _)]
        have hf := Faulty.index (s := s) (r := (c :: cs).drop (decimal (c :: cs))) ha
          (by rwa [List.take_append_drop]) (decimal_take hd) (by
            intro v hv hp
            rw [List.take_append_drop] at hp
            rw [hlen]
            exact decimal_max hv hp) hr
        rwa [List.take_append_drop, hlen] at hf
    · rename_i ha
      split at h
      · cases h
      · rename_i i hi
        cases h
        exact .number hd (by simpa using ha) ((readNumber_eq_error hd).1 hi)
  rename_i hdigit
  split at h
  · rename_i hc
    subst hc
    obtain ⟨w, t, r, rfl, hw, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := readString_error h
    · exact .escape (.inl rfl) hw hs
    · exact .openText (.inl rfl) hw hs
  rename_i hquote
  have punct : readPunct s (c :: cs) = .error f → Faulty s (c :: cs) f := by
    intro h
    unfold readPunct at h
    split at h
    · cases h
    · rename_i hm
      cases h
      refine .unexpected ?_ hword hdigit (Punct.munch_eq_none.1 hm)
      simp only [not_or] at hblank
      simp [hblank, hnl, hquote]
  split at h
  · exact punct h
  · rename_i i is ho
    split at h
    · rename_i hc
      obtain ⟨hd, rfl⟩ := hc
      have hi : s.atInterpolation := by simp [State.atInterpolation, ho, hd]
      have hw : ∀ c ∈ cs.takeWhile isSpecChar, isSpecChar c := fun c hc => mem_takeWhile hc
      have hr := startsWith_dropWhile isSpecChar cs
      unfold readSpec at h
      simp only at h
      split at h
      · rename_i hb
        split at h
        · cases h
        · rename_i hn
          cases h
          have hf := Faulty.spec (s := s) hi hw hb (by
            intro spec hv ht
            rw [Spec.read_eq_some.2 ⟨hv, ht⟩] at hn
            cases hn)
          rwa [List.cons_append, List.takeWhile_append_dropWhile] at hf
      · rename_i hb
        cases h
        have he : EndsLine (cs.dropWhile isSpecChar) := by
          cases hv : cs.dropWhile isSpecChar with
          | nil => exact .inl rfl
          | cons d v =>
            rw [hv] at hr hb
            simp only [startsWith_cons, isSpecChar, Bool.and_eq_false_iff, bne_eq_false_iff_eq]
              at hr
            rcases hr with rfl | rfl
            · exact absurd rfl hb
            · exact .inr ⟨v, rfl⟩
        have hf := Faulty.openSpec (s := s) hi hw he
        rwa [List.cons_append, List.takeWhile_append_dropWhile] at hf
    split at h
    · rename_i hc
      obtain ⟨hd, rfl⟩ := hc
      have hi : InString s '}' := .inr ⟨by simp [State.atInterpolation, ho, hd], rfl⟩
      obtain ⟨w, t, r, rfl, hw, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := readString_error h
      · exact .escape hi hw hs
      · rw [firstQuote_inner ho]
        exact .openText hi hw hs
    · exact punct h

theorem readString_append {s : State} {first : Bool} {q : Nat} {c : Char} {w t r : Text}
    {stop : Stop} (hw : Body w t) (hs : StopsAt stop r) : readString s first q c (w ++ r) =
      match stop with
      | .quote => .ok (.token (if first then .str t else .strTail t) (c :: w ++ ['"']),
          s.past (w.length + 2))
      | .brace => .ok (.token (if first then .strHead t else .strMid t) (c :: w ++ ['{']),
          { s.past (w.length + 2) with opened := ⟨0, q⟩ :: s.opened })
      | .doubleBrace | .badEscape => .error ⟨.invalidEscape, s.offset + w.length + 1⟩
      | .endOfLine => .error ⟨.unterminatedString, s.firstQuote q⟩ := by
  simp only [readString, scan_append hw hs, List.take_left]
  cases stop <;> rfl

theorem next_string {s : State} {c : Char} (h : InString s c) (cs : Text) :
    ∃ s' first q, next s c cs = readString s' first q c cs ∧ s'.offset = s.offset
      ∧ s'.firstQuote q = s.firstQuote s.offset := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact ⟨s, true, s.offset, by simp [next, isWordStart], rfl, rfl⟩
  · obtain ⟨i, is, ho, hd⟩ := atInterpolation_eq h
    have hw : isWordStart '}' = false := by decide
    exact ⟨{ s with opened := is }, false, i.quote, by simp [next, ho, hd, hw], rfl,
      firstQuote_inner ho⟩

theorem next_colon {s : State} (h : s.atInterpolation) (cs : Text) :
    next s ':' cs = readSpec s cs := by
  obtain ⟨i, is, ho, hd⟩ := atInterpolation_eq h
  have hw : isWordStart ':' = false := by decide
  simp [next, ho, hd, hw]

theorem isSpecChar_run {w r : Text} (hw : ∀ c ∈ w, isSpecChar c)
    (hr : startsWith isSpecChar r = false) :
    (w ++ r).takeWhile isSpecChar = w ∧ (w ++ r).dropWhile isSpecChar = r :=
  ⟨takeWhile_run hw hr, dropWhile_run hw hr⟩

theorem next_unexpected {s : State} {c : Char} {cs : Text} (hc : c ∉ [' ', '\t', '\n', '"'])
    (hw : ¬ isWordStart c) (hd : ¬ c.isDigit) (hp : ∀ p : Punct, ¬ p.text <+: c :: cs) :
    next s c cs = .error ⟨.unexpectedCharacter, s.offset⟩ := by
  have hread : readPunct s (c :: cs) = .error ⟨.unexpectedCharacter, s.offset⟩ := by
    simp [readPunct, Punct.munch_eq_none.2 hp]
  have ne : ∀ (p : Punct) (d : Char), p.text = [d] → c ≠ d := by
    rintro p d ht rfl
    exact hp p (by rw [ht]; exact ⟨cs, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  simp only [next, hc, hw, hd, ne .slash '/' rfl, ne .colon ':' rfl, ne .rbrace '}' rfl, or_self,
    false_and, and_false, Bool.false_eq_true, ite_false, hread]
  cases s.opened <;> rfl

/-- The lexer reports whatever breaks a rule. -/
theorem next_error_complete {s : State} {c : Char} {cs : Text} {f : Fault}
    (h : Faulty s (c :: cs) f) : next s c cs = .error f := by
  generalize hx : c :: cs = x at h
  cases h with
  | unexpected hc hw hd hp =>
    cases hx
    exact next_unexpected hc hw hd hp
  | @noLetter w r hw hr hne hal =>
    have hc : isWordStart c := by
      obtain ⟨d, v, rfl, hd, _⟩ := hw
      cases hx
      exact hd
    have hn := wordStart_ne hc
    have ht := wordTok_eq_none.2 ⟨hne, hal⟩
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true]
    simp [readWord, hx, takeWhile_run hw.all hr, ht]
  | number hd ha hb =>
    subst hx
    have hc : c.isDigit := hd
    have hn := digit_ne hc
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true, Bool.false_eq_true]
    simp [readDigits, ha, (readNumber_eq_error hd).2 hb]
  | leadingZero ha hz =>
    subst hx
    have hd : c.isDigit := by
      unfold Stilt.Lexical.leadingZero at hz
      split at hz
      · rename_i heq
        cases heq
        decide
      · cases hz
    have hn := digit_ne hd
    simp only [next, hn, hd, false_and, or_self, ite_false, ite_true, Bool.false_eq_true]
    simp [readDigits, ha, readIndex, hz]
  | @index w r ha hz hw hm hr =>
    have hd : startsWith Char.isDigit (c :: cs) := by
      obtain ⟨d, v, rfl, hd⟩ := hw.head_digit
      rw [hx]
      exact hd
    have hc : c.isDigit := hd
    have hn := digit_ne hc
    have hlen : decimal (w ++ r) = w.length := by
      refine Nat.le_antisymm ?_ (decimal_max hw (List.prefix_append w r))
      have := hm _ (decimal_take (hx ▸ hd)) (List.take_prefix _ _)
      rwa [List.length_take, Nat.min_eq_left (decimal_le _)] at this
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true, Bool.false_eq_true]
    simp [readDigits, ha, hx, readIndex, hz, hlen, hr]
  | escape hi hw hs =>
    cases hx
    obtain ⟨s', first, q, hn, ho, _⟩ := next_string hi _
    refine hn.trans ?_
    rcases hs with hs | hs <;> exact (readString_append hw hs).trans (by rw [ho])
  | openText hi hw hs =>
    cases hx
    obtain ⟨s', first, q, hn, _, hq⟩ := next_string hi _
    exact hn.trans ((readString_append (stop := .endOfLine) hw hs).trans (by rw [hq]))
  | openCode ho he =>
    rcases he with rfl | ⟨v, rfl⟩
    · cases hx
    · cases hx
      simp [next, ho]
  | @openSpec w r hi hw he =>
    cases hx
    have hr := isSpecChar_run (r := r) hw (by rcases he with rfl | ⟨v, rfl⟩ <;> rfl)
    have hb : ∀ {r : Text}, EndsLine r → r.head? ≠ some '}' := by
      rintro r (rfl | ⟨v, rfl⟩) <;> simp
    rw [next_colon hi]
    simp [readSpec, hr, hb he]
  | @spec w r hi hw hb hn =>
    cases hx
    have hs : startsWith isSpecChar r = false := by
      cases r with
      | nil => rfl
      | cons d r =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        rfl
    have hr := isSpecChar_run hw hs
    have hread : Spec.read w = none := by
      cases h : Spec.read w with
      | none => rfl
      | some spec =>
        have := Spec.read_eq_some.1 h
        exact absurd this.2 (hn spec this.1)
    rw [next_colon hi]
    simp [readSpec, hr, hb, hread]

/-- The lexer reports an error exactly where and when a text breaks a rule. -/
theorem next_eq_error {s : State} {c : Char} {cs : Text} {f : Fault} :
    next s c cs = .error f ↔ Faulty s (c :: cs) f :=
  ⟨next_error_sound, next_error_complete⟩

/-! ## A whole text -/

/-- `Fails s cs ps f`: from the state `s`, the rules read the text `cs` into the pieces `ps`, then
find the error `f`. -/
inductive Fails : State → Text → List Piece → Fault → Prop where
  | here {s : State} {cs : Text} {f : Fault} : Faulty s cs f → Fails s cs [] f
  | later {s s' : State} {p : Piece} {r : Text} {ps : List Piece} {f : Fault} :
      Reads s p r s' → Fails s' r ps f → Fails s (p.text ++ r) (p :: ps) f

theorem faulty_nil {s : State} {f : Fault} :
    Faulty s [] f ↔ s.opened ≠ [] ∧ f = ⟨.unterminatedString, s.firstQuote s.offset⟩ := by
  constructor
  · intro h
    generalize hx : ([] : Text) = x at h
    cases h with
    | openCode ho _ => exact ⟨ho, rfl⟩
    | noLetter hw _ _ _ => obtain ⟨_, _, rfl, _⟩ := hw; cases hx
    | number hd _ _ => subst hx; cases hd
    | leadingZero _ hz => subst hx; cases hz
    | index _ _ hw _ _ => obtain ⟨_, _, rfl, _⟩ := hw.head_digit; cases hx
    | _ => cases hx
  · rintro ⟨ho, rfl⟩
    exact .openCode ho (.inl rfl)

theorem run_fails {n : Nat} {s : State} {cs : Text} {ps : List Piece} {f : Fault}
    (hn : cs.length ≤ n) (h : run n s cs = (ps, some f)) : Fails s cs ps f := by
  induction n generalizing s cs ps with
  | zero =>
    cases cs with
    | nil =>
      simp only [run, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · cases h
      · cases h
        exact .here (faulty_nil.2 ⟨‹_›, rfl⟩)
    | cons c cs => simp at hn
  | succ n ih =>
    cases cs with
    | nil =>
      simp only [run, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · cases h
      · cases h
        exact .here (faulty_nil.2 ⟨‹_›, rfl⟩)
    | cons c cs =>
      simp only [run] at h
      split at h
      · rename_i g hg
        cases h
        exact .here (next_error_sound hg)
      · rename_i p s' hp
        obtain ⟨r, hr, hreads⟩ := next_sound hp
        rw [hr, List.drop_left] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [hr]
        have := List.length_pos_iff.2 hreads.text_ne_nil
        have hl := congrArg List.length hr
        simp only [List.length_cons, List.length_append] at hl hn
        exact .later hreads (ih (by omega) (Prod.ext rfl h))

theorem fails_run {n : Nat} {s : State} {cs : Text} {ps : List Piece} {f : Fault}
    (hn : cs.length ≤ n) (h : Fails s cs ps f) : run n s cs = (ps, some f) := by
  induction h generalizing n with
  | @here s cs f hf =>
    cases cs with
    | nil =>
      obtain ⟨ho, rfl⟩ := faulty_nil.1 hf
      cases n <;> simp [run, ho]
    | cons c cs =>
      cases n with
      | zero => simp at hn
      | succ n => simp [run, next_error_complete hf]
  | @later s s' p r ps f hr _ ih =>
    obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil hr.text_ne_nil
    have hd : (c :: (v ++ r)).drop p.text.length = r := by
      rw [← List.cons_append, ← hv]
      exact List.drop_left
    rw [hv] at hn ⊢
    cases n with
    | zero => simp at hn
    | succ n =>
      have := next_complete (c := c) (cs := v ++ r) (by rw [hv]; rfl) hr
      simp only [List.cons_append, List.length_cons, List.length_append] at hn
      simp only [List.cons_append, run, this, hd, ih (n := n) (by omega)]

/-- The lexer finds an error in a text, after some pieces, exactly when the rules do. -/
theorem fails_iff {cs : Text} {ps : List Piece} {f : Fault} :
    lex cs = (ps, some f) ↔ Fails {} cs ps f :=
  ⟨run_fails (Nat.le_refl _), fails_run (Nat.le_refl _)⟩

/-- The rules decide every text, in one way: they read it to its end, or up to one first error. -/
theorem lexes_or_fails (cs : Text) :
    (∃ ps, Lexes {} cs ps ∧ ∀ ps' f, ¬ Fails {} cs ps' f)
      ∨ ∃ ps f, Fails {} cs ps f ∧ (∀ ps', ¬ Lexes {} cs ps')
        ∧ ∀ ps' f', Fails {} cs ps' f' → ps' = ps ∧ f' = f := by
  cases h : lex cs with
  | mk ps o =>
    cases o with
    | none =>
      refine .inl ⟨ps, lexes_iff.1 h, fun ps' f hf => ?_⟩
      rw [fails_iff.2 hf] at h
      cases h
    | some f =>
      refine .inr ⟨ps, f, fails_iff.1 h, fun ps' hl => ?_, fun ps' f' hf => ?_⟩
      · rw [lexes_iff.2 hl] at h
        cases h
      · rw [fails_iff.2 hf] at h
        cases h
        exact ⟨rfl, rfl⟩

end Stilt.Lexical
