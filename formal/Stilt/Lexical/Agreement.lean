import Stilt.Lexical.Rules

/-!
# The lexer reads what the rules let it read

`next_eq_ok` is the agreement of the lexer's step with the rules of `Reads`, and
`lexes_iff` that of the whole lexer with `Lexes`, the rules applied until the end of a
text. So the lexer is total and deterministic, and its pieces give the source back.
-/

namespace Stilt.Lexical

/-! ## One piece -/

theorem startsWith_endsLine {r : Text} (h : EndsLine r) :
    startsWith (· != '\n') r = false := by
  rcases h with rfl | ⟨v, rfl⟩ <;> rfl

theorem endsLine_dropWhile (cs : Text) : EndsLine (cs.dropWhile (· != '\n')) := by
  have := startsWith_dropWhile (· != '\n') cs
  cases h : cs.dropWhile (· != '\n') with
  | nil => exact .inl rfl
  | cons c v =>
    rw [h] at this
    simp only [startsWith_cons, bne_eq_false_iff_eq] at this
    exact .inr ⟨v, by rw [this]⟩

theorem wordStart_ne {c : Char} (h : isWordStart c) :
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '/' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isWordStart] at h

theorem digit_ne {c : Char} (h : c.isDigit) :
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '/' ∧ isWordStart c = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 4 rintro rfl; simp at h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at h
  have h9 := h.2
  simp only [isWordStart, Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun hu => absurd (UInt32.le_trans hu.1 h9) (by decide)
  · exact .inl fun hl => absurd (UInt32.le_trans hl h9) (by decide)
  · rintro rfl
    exact absurd h9 (by decide)

/-- An operator or punctuation token begins with no character of another piece's. -/
theorem Punct.head_ne (p : Punct) {c : Char} {v : Text} (h : p.text = c :: v) :
    (c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '"') ∧ isWordStart c = false ∧ c.isDigit = false := by
  cases p <;> cases h <;> decide

theorem Punct.head_slash (p : Punct) {r x : Text} (h : p.text ++ r = '/' :: '/' :: x) :
    p = .slash ∧ r.head? = some '/' := by
  cases p <;> simp_all [Punct.text]

theorem Punct.head_colon (p : Punct) {v : Text} (h : p.text = ':' :: v) : p = .colon := by
  cases p <;> simp_all [Punct.text]

theorem Punct.head_rbrace (p : Punct) {v : Text} (h : p.text = '}' :: v) : p = .rbrace := by
  cases p <;> simp_all [Punct.text]

theorem atInterpolation_eq {s : State} (h : s.atInterpolation) :
    ∃ i is, s.opened = i :: is ∧ i.depth = 0 := by
  unfold State.atInterpolation at h
  split at h
  · cases h
  · exact ⟨_, _, ‹_›, by simpa using h⟩

/-- The rules let the lexer read whatever it reads. -/
theorem next_sound {s s' : State} {c : Char} {cs : Text} {p : Piece}
    (h : next s c cs = .ok (p, s')) : ∃ r, c :: cs = p.text ++ r ∧ Reads s p r s' := by
  unfold next at h
  split at h
  · rename_i hc
    cases h
    exact ⟨cs, rfl, .blank hc⟩
  split at h
  · rename_i hc
    subst hc
    split at h
    · cases h
      exact ⟨cs, rfl, .newline ‹_›⟩
    · cases h
  split at h
  · rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    cases cs with
    | nil => cases hc
    | cons d cs =>
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      cases h
      refine ⟨cs.dropWhile (· != '\n'), by simp [Piece.text], .comment ?_ (endsLine_dropWhile _)⟩
      intro c hc
      simpa using mem_takeWhile hc
  split at h
  · rename_i hc
    obtain ⟨w, r, t, hw, hword, hr, ht, rfl, rfl⟩ := (readWord_eq_ok hc).1 h
    exact ⟨r, hw, .word hword hr ht⟩
  split at h
  · rename_i hc
    obtain ⟨w, r, hw, hr, rfl, ⟨ha, hd, rfl⟩ | ⟨ha, k, hl, rfl⟩⟩ := (readDigits_eq_ok hc).1 h
    · exact ⟨r, hw, .index ha hd hr⟩
    · exact ⟨r, hw, .number ha hl hr⟩
  split at h
  · rename_i hc
    subst hc
    obtain ⟨w, t, r, hw, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hr, rfl, rfl⟩⟩ := readString_eq_ok.1 h
    · exact ⟨r, by simp [Piece.text], .string hw⟩
    · exact ⟨r, by simp [Piece.text], .head hw hr⟩
  rename_i h₁ h₂ h₃ h₄ h₅ h₆
  have punct : ∀ {p s'}, readPunct s (c :: cs) = .ok (p, s') →
      (s.atInterpolation → c ≠ ':' ∧ c ≠ '}') → ∃ r, c :: cs = p.text ++ r ∧ Reads s p r s' := by
    intro p s' h hi
    obtain ⟨q, r, hq, hl, rfl, rfl⟩ := readPunct_eq_ok.1 h
    refine ⟨r, hq, .punct hl ?_ ?_⟩
    · rintro rfl hr
      cases r with
      | nil => cases hr
      | cons d r =>
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        cases hq
        exact h₃ ⟨rfl, rfl⟩
    · intro ha
      obtain ⟨hc, hb⟩ := hi ha
      constructor <;> rintro rfl <;> simp_all [Punct.text]
  split at h
  · rename_i ho
    exact punct h (by simp [State.atInterpolation, ho])
  · rename_i i is ho
    split at h
    · rename_i hc
      obtain ⟨hd, rfl⟩ := hc
      obtain ⟨spec, r, rfl, hv, hs, hr, rfl, rfl⟩ := readSpec_eq_ok.1 h
      exact ⟨r, rfl, .format (by simp [State.atInterpolation, ho, hd]) hv hs hr⟩
    split at h
    · rename_i hc
      obtain ⟨hd, rfl⟩ := hc
      obtain ⟨w, t, r, hw, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hr, rfl, rfl⟩⟩ := readString_eq_ok.1 h
      · exact ⟨r, by simp [Piece.text], .tail ho hd hw⟩
      · exact ⟨r, by simp [Piece.text], .mid ho hd hw hr⟩
    · rename_i hc hb
      refine punct h fun ha => ?_
      have hd : i.depth = 0 := by simpa [State.atInterpolation, ho] using ha
      exact ⟨fun e => hc ⟨hd, e⟩, fun e => hb ⟨hd, e⟩⟩

/-- The lexer reads whatever the rules let it read. -/
theorem next_complete {s s' : State} {c : Char} {cs r : Text} {p : Piece}
    (hp : c :: cs = p.text ++ r) (h : Reads s p r s') : next s c cs = .ok (p, s') := by
  cases h with
  | blank hc => cases hp; simp [next, hc]
  | newline ho => cases hp; simp [next, ho]
  | comment hw hr =>
    cases hp
    have hw : ∀ c ∈ _, (c != '\n') := fun c hc => by simpa using hw c hc
    simp [next, takeWhile_run hw (startsWith_endsLine hr)]
  | word hw hr ht =>
    have hc : isWordStart c := by
      obtain ⟨d, v, rfl, hd, _⟩ := hw
      cases hp
      exact hd
    have hn := wordStart_ne hc
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true]
    exact (readWord_eq_ok hc).2 ⟨_, r, _, hp, hw, hr, ht, rfl, rfl⟩
  | number ha hl hr =>
    have hc : c.isDigit := by
      obtain ⟨d, v, hv, hd⟩ := hl.1.head_digit
      simp only [Piece.text, hv] at hp
      cases hp
      exact hd
    have hn := digit_ne hc
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true, Bool.false_eq_true]
    exact (readDigits_eq_ok hc).2 ⟨_, r, hp, hr, rfl, .inr ⟨ha, _, hl, rfl⟩⟩
  | index ha hd hr =>
    have hc : c.isDigit := by
      obtain ⟨d, v, hv, hd⟩ := hd.head_digit
      simp only [Piece.text, hv] at hp
      cases hp
      exact hd
    have hn := digit_ne hc
    simp only [next, hn, hc, false_and, or_self, ite_false, ite_true, Bool.false_eq_true]
    exact (readDigits_eq_ok hc).2 ⟨_, r, hp, hr, rfl, .inl ⟨ha, hd, rfl⟩⟩
  | @punct p _ hl hs hi =>
    obtain ⟨d, v, hv⟩ := List.exists_cons_of_ne_nil p.text_ne_nil
    have hdc : d = c := by
      simp only [Piece.text, hv, List.cons_append, List.cons.injEq] at hp
      exact hp.1.symm
    subst hdc
    have hn := p.head_ne hv
    have hslash : ¬ (d = '/' ∧ cs.head? = some '/') := by
      rintro ⟨rfl, hh⟩
      cases cs with
      | nil => cases hh
      | cons e cs =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨rfl, hr⟩ := p.head_slash hp.symm
        exact hs rfl hr
    have hread := (readPunct_eq_ok (s := s)).2 ⟨p, r, hp, hl, rfl, rfl⟩
    simp only [next, hn, hslash, or_self, ite_false, Bool.false_eq_true]
    split
    · exact hread
    · rename_i i is ho
      have hd : ∀ e, i.depth = 0 ∧ d = e → p ≠ .colon ∧ p ≠ .rbrace := fun e h =>
        hi (by simp [State.atInterpolation, ho, h.1])
      rw [ite_eq_right fun h => (hd _ h).1 (p.head_colon (h.2 ▸ hv)),
        ite_eq_right fun h => (hd _ h).2 (p.head_rbrace (h.2 ▸ hv))]
      exact hread
  | string hw =>
    simp only [Piece.text, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact readString_eq_ok.2 ⟨_, _, r, hw, .inl ⟨rfl, rfl, rfl⟩⟩
  | head hw hr =>
    simp only [Piece.text, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact readString_eq_ok.2 ⟨_, _, r, hw, .inr ⟨rfl, hr, rfl, rfl⟩⟩
  | format ha hv hs hr =>
    obtain ⟨i, is, ho, hd⟩ := atInterpolation_eq ha
    simp only [Piece.text, List.cons_append, List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have := (readSpec_eq_ok (s := s)).2 ⟨_, r, rfl, hv, hs, hr, rfl, rfl⟩
    have h₁ : isWordStart ':' = false := by decide
    simpa [next, ho, hd, h₁] using this
  | @mid i is w t _ ho hd hw hr =>
    simp only [Piece.text, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have := (readString_eq_ok (s := { s with opened := is }) (first := false) (q := i.quote)
      (c := '}')).2 ⟨w, t, r, hw, .inr ⟨rfl, hr, rfl, rfl⟩⟩
    have h₁ : isWordStart '}' = false := by decide
    simpa [next, ho, hd, h₁, partTok, State.past] using this
  | @tail i is w t _ ho hd hw =>
    simp only [Piece.text, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have := (readString_eq_ok (s := { s with opened := is }) (first := false) (q := i.quote)
      (c := '}')).2 ⟨w, t, r, hw, .inl ⟨rfl, rfl, rfl⟩⟩
    have h₁ : isWordStart '}' = false := by decide
    simpa [next, ho, hd, h₁, partTok, State.past] using this

/-- The lexer reads a piece exactly when the rules let it. -/
theorem next_eq_ok {s s' : State} {c : Char} {cs : Text} {p : Piece} :
    next s c cs = .ok (p, s') ↔ ∃ r, c :: cs = p.text ++ r ∧ Reads s p r s' :=
  ⟨next_sound, fun ⟨_, hp, h⟩ => next_complete hp h⟩

/-- The rules name at most one piece at each point of a text. -/
theorem Reads.unique {s s₁ s₂ : State} {p₁ p₂ : Piece} {r₁ r₂ : Text} (h₁ : Reads s p₁ r₁ s₁)
    (h₂ : Reads s p₂ r₂ s₂) (h : p₁.text ++ r₁ = p₂.text ++ r₂) :
    p₁ = p₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil h₁.text_ne_nil
  have e₁ := next_complete (c := c) (cs := v ++ r₁) (by rw [hv]; rfl) h₁
  have e₂ := next_complete (c := c) (cs := v ++ r₁) (by rw [← h, hv]; rfl) h₂
  rw [e₁] at e₂
  cases e₂
  exact ⟨rfl, List.append_cancel_left h, rfl⟩

/-! ## A whole text -/

/-- `Lexes s cs ps`: from the state `s`, the rules read the text `cs` into the pieces `ps`, and
leave no interpolation open. -/
inductive Lexes : State → Text → List Piece → Prop where
  | done {s : State} : s.opened = [] → Lexes s [] []
  | piece {s s' : State} {p : Piece} {r : Text} {ps : List Piece} : Reads s p r s' →
      Lexes s' r ps → Lexes s (p.text ++ r) (p :: ps)

theorem run_lexes {n : Nat} {s : State} {cs : Text} {ps : List Piece} (hn : cs.length ≤ n)
    (h : run n s cs = (ps, none)) : Lexes s cs ps := by
  induction n generalizing s cs ps with
  | zero =>
    cases cs with
    | nil =>
      simp only [run, Prod.mk.injEq, ite_eq_left_iff, reduceCtorEq, imp_false,
        Classical.not_not] at h
      rw [← h.1]
      exact .done h.2
    | cons c cs => simp at hn
  | succ n ih =>
    cases cs with
    | nil =>
      simp only [run, Prod.mk.injEq, ite_eq_left_iff, reduceCtorEq, imp_false,
        Classical.not_not] at h
      rw [← h.1]
      exact .done h.2
    | cons c cs =>
      simp only [run] at h
      split at h
      · cases h
      · rename_i p s' hp
        obtain ⟨r, hr, hreads⟩ := next_sound hp
        rw [hr, List.drop_left] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [hr]
        have := List.length_pos_iff.2 hreads.text_ne_nil
        have hl := congrArg List.length hr
        simp only [List.length_cons, List.length_append] at hl hn
        exact .piece hreads (ih (by omega) (Prod.ext rfl h))

theorem lexes_run {n : Nat} {s : State} {cs : Text} {ps : List Piece} (hn : cs.length ≤ n)
    (h : Lexes s cs ps) : run n s cs = (ps, none) := by
  induction h generalizing n with
  | done ho => cases n <;> simp [run, ho]
  | @piece s s' p r ps hr _ ih =>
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

/-- The lexer reads a text into some pieces exactly when the rules do. -/
theorem lexes_iff {cs : Text} {ps : List Piece} : lex cs = (ps, none) ↔ Lexes {} cs ps :=
  ⟨run_lexes (Nat.le_refl _), lexes_run (Nat.le_refl _)⟩

/-- Every tool reads a text into the same pieces: the rules read it in one way. -/
theorem Lexes.unique {cs : Text} {ps ps' : List Piece} (h : Lexes {} cs ps)
    (h' : Lexes {} cs ps') : ps = ps' := by
  have := lexes_iff.2 h
  rw [lexes_iff.2 h'] at this
  exact (Prod.mk.inj this).1.symm

/-- The pieces give back the text that they were read from. -/
theorem Lexes.text {s : State} {cs : Text} {ps : List Piece} (h : Lexes s cs ps) :
    ps.flatMap Piece.text = cs := by
  induction h with
  | done => rfl
  | piece _ _ ih => simp [ih]

/-- Whether or not a text has a lexical error, its pieces give it back, up to the error. -/
theorem lex_prefix (cs : Text) :
    ∃ r, cs = (lex cs).1.flatMap Piece.text ++ r ∧ ((lex cs).2 = none → r = []) := by
  have key : ∀ n s (cs : Text), cs.length ≤ n → ∃ r,
      cs = (run n s cs).1.flatMap Piece.text ++ r ∧ ((run n s cs).2 = none → r = []) := by
    intro n
    induction n with
    | zero =>
      intro s cs hn
      cases cs with
      | nil => exact ⟨[], by simp [run]⟩
      | cons c cs => simp at hn
    | succ n ih =>
      intro s cs hn
      cases cs with
      | nil => exact ⟨[], by simp [run]⟩
      | cons c cs =>
        simp only [run]
        split
        · exact ⟨c :: cs, by simp⟩
        · rename_i p s' hp
          obtain ⟨r, hr, hreads⟩ := next_sound hp
          have := List.length_pos_iff.2 hreads.text_ne_nil
          have hl := congrArg List.length hr
          simp only [List.length_cons, List.length_append] at hl hn
          obtain ⟨r', hr', he⟩ := ih s' r (by omega)
          refine ⟨r', ?_, ?_⟩
          · rw [hr, List.drop_left]
            simp only [List.flatMap_cons, List.append_assoc]
            rw [← hr']
          · rw [hr, List.drop_left]
            exact he
  exact key _ _ _ (Nat.le_refl _)

end Stilt.Lexical
