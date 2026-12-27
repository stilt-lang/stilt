import Stilt.Lexical.Lexer

/-!
# The rules of the lexer

`Reads s p r s'` says that the rules of the Reference's lexical chapter let the
lexer, in the state `s`, read the piece `p` when the text goes on with `r`, and leave
it in the state `s'`. `next_eq_ok` shows that the lexer reads a piece exactly when the
rules let it. So the rules name one piece at each point of a text, and the lexer finds
it.
-/

namespace Stilt.Lexical

/-- `r` is where a line ends. -/
def EndsLine (r : Text) : Prop := r = [] ∨ ∃ v, r = '\n' :: v

/-- The rules that a piece is read by. -/
inductive Reads : State → Piece → Text → State → Prop where
  /-- A space or a tab stands between tokens (lexical.whitespace). -/
  | blank {s : State} {c : Char} {r : Text} : c = ' ' ∨ c = '\t' →
      Reads s (.blank c) r (s.past 1)
  /-- A newline stands between tokens, outside every interpolation (lexical.string-literals). -/
  | newline {s : State} {r : Text} : s.opened = [] → Reads s .newline r (s.past 1)
  /-- A comment runs to the end of its line (lexical.line-comments). -/
  | comment {s : State} {w r : Text} : (∀ c ∈ w, c ≠ '\n') → EndsLine r →
      Reads s (.comment w) r (s.past (w.length + 2))
  /-- A word goes on as long as it can, and is a keyword, the wildcard or an identifier
  (lexical.identifiers). -/
  | word {s : State} {w r : Text} {t : Tok} : IsWord w → startsWith isWordChar r = false →
      wordTok w = some t → Reads s (.token t w) r (s.past w.length)
  /-- A number is the longest literal, and no letter, digit or `_` follows it
  (lexical.integer-literals, lexical.float-literals). -/
  | number {s : State} {k : NumberKind} {w r : Text} : s.afterDot = false →
      LongestNumber k w r → startsWith isWordChar r = false →
      Reads s (.token (numberTok k w) w) r (s.past w.length)
  /-- Directly after a `.`, digits are a decimal integer (lexical.digits-after-dot). -/
  | index {s : State} {w r : Text} : s.afterDot → Decimal w → startsWith isWordChar r = false →
      Reads s (.token (numberTok .int w) w) r (s.past w.length)
  /-- An operator or punctuation token is the longest that the text begins with, and begins no
  comment, no format spec and no end of an interpolation (lexical.tokens). -/
  | punct {s : State} {p : Punct} {r : Text} : p.Longest (p.text ++ r) →
      (p = .slash → r.head? ≠ some '/') →
      (s.atInterpolation → p ≠ .colon ∧ p ≠ .rbrace) →
      Reads s (.token (.punct p) p.text) r (s.punct p)
  /-- A string literal with no interpolation (lexical.string-literals). -/
  | string {s : State} {w t r : Text} : Body w t →
      Reads s (.token (.str t) ('"' :: w ++ ['"'])) r (s.past (w.length + 2))
  /-- A string literal up to its first interpolation (lexical.interpolation). -/
  | head {s : State} {w t r : Text} : Body w t → r.head? ≠ some '{' →
      Reads s (.token (.strHead t) ('"' :: w ++ ['{'])) r
        { s.past (w.length + 2) with opened := ⟨0, s.offset⟩ :: s.opened }
  /-- A format spec, up to the `}` that ends its interpolation (lexical.format-specs). -/
  | format {s : State} {spec : Spec} {r : Text} : s.atInterpolation → spec.Valid →
      (∀ c ∈ spec.text, isSpecChar c) → r.head? = some '}' →
      Reads s (.token (.format spec) (':' :: spec.text)) r (s.past (spec.text.length + 1))
  /-- The text between two interpolations. -/
  | mid {s : State} {i : Interpolation} {is : List Interpolation} {w t r : Text} :
      s.opened = i :: is → i.depth = 0 → Body w t → r.head? ≠ some '{' →
      Reads s (.token (.strMid t) ('}' :: w ++ ['{'])) r
        { s.past (w.length + 2) with opened := ⟨0, i.quote⟩ :: is }
  /-- The text after the last interpolation, which goes back to the mode around the literal
  (lexical.nested-interpolation). -/
  | tail {s : State} {i : Interpolation} {is : List Interpolation} {w t r : Text} :
      s.opened = i :: is → i.depth = 0 → Body w t →
      Reads s (.token (.strTail t) ('}' :: w ++ ['"'])) r
        { s.past (w.length + 2) with opened := is }

/-- A piece is never empty, so the lexer always goes on. -/
theorem Reads.text_ne_nil {s s' : State} {p : Piece} {r : Text} (h : Reads s p r s') :
    p.text ≠ [] := by
  cases h with
  | word hw => obtain ⟨c, cs, rfl, _⟩ := hw; simp [Piece.text]
  | number _ hw =>
    obtain ⟨hw, _⟩ := hw
    have pos : ∀ {i : Text}, Decimal i → i ≠ [] := fun h => List.length_pos_iff.1 h.length_pos
    cases hw with
    | decimal h => exact pos h
    | based _ _ => simp [Piece.text]
    | fraction h _ => simp [Piece.text]
    | exponent h _ => simp [Piece.text, pos h]
    | both h _ _ => simp [Piece.text]
  | index _ hw => exact List.length_pos_iff.1 hw.length_pos
  | @punct p _ _ _ => exact p.text_ne_nil
  | _ => simp [Piece.text]

/-! ## What each reader reads -/

theorem isWord_takeWhile {c : Char} {cs : Text} (h : isWordStart c) :
    IsWord ((c :: cs).takeWhile isWordChar) := by
  rw [List.takeWhile_cons_of_pos (isWordChar_of_start h)]
  exact ⟨c, _, rfl, h, fun d hd => mem_takeWhile hd⟩

theorem IsWord.all {w : Text} (h : IsWord w) : ∀ c ∈ w, isWordChar c := by
  obtain ⟨c, cs, rfl, hc, hcs⟩ := h
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact isWordChar_of_start hc
  · exact hcs d hd

/-! ## The lexer follows the rules -/

theorem readWord_eq_ok {s s' : State} {c : Char} {cs : Text} {p : Piece} (hc : isWordStart c) :
    readWord s (c :: cs) = .ok (p, s') ↔ ∃ w r t, c :: cs = w ++ r ∧ IsWord w
      ∧ startsWith isWordChar r = false ∧ wordTok w = some t ∧ p = .token t w
      ∧ s' = s.past w.length := by
  constructor
  · intro h
    unfold readWord at h
    simp only at h
    split at h
    · rename_i t ht
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, (c :: cs).dropWhile isWordChar, t, List.takeWhile_append_dropWhile.symm,
        isWord_takeWhile hc, startsWith_dropWhile _ _, ht, rfl, rfl⟩
    · cases h
  · rintro ⟨w, r, t, hw, hword, hr, ht, rfl, rfl⟩
    simp [readWord, hw, takeWhile_run hword.all hr, ht]

theorem readDigits_eq_ok {s s' : State} {c : Char} {cs : Text} {p : Piece} (hc : c.isDigit) :
    readDigits s (c :: cs) = .ok (p, s') ↔ ∃ w r, c :: cs = w ++ r
      ∧ startsWith isWordChar r = false ∧ s' = s.past w.length
      ∧ ((s.afterDot ∧ Decimal w ∧ p = .token (numberTok .int w) w)
        ∨ (s.afterDot = false ∧ ∃ k, LongestNumber k w r ∧ p = .token (numberTok k w) w)) := by
  have hd : startsWith Char.isDigit (c :: cs) := hc
  constructor
  · intro h
    unfold readDigits at h
    split at h
    · rename_i ha
      split at h
      · rename_i n hn
        obtain ⟨w, r, hw, rfl, hdec, hr⟩ := (readIndex_eq_ok hd).1 hn
        simp only [hw, List.take_left, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨w, r, hw, hr, h.2.symm, .inl ⟨ha, hdec, h.1.symm⟩⟩
      · cases h
    · rename_i ha
      split at h
      · rename_i k n hn
        obtain ⟨w, r, hw, rfl, hl, hr⟩ := (readNumber_eq_ok hd).1 hn
        simp only [hw, List.take_left, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨w, r, hw, hr, h.2.symm, .inr ⟨by simpa using ha, k, hl, h.1.symm⟩⟩
      · cases h
  · rintro ⟨w, r, hw, hr, rfl, ⟨ha, hdec, rfl⟩ | ⟨ha, k, hl, rfl⟩⟩
    · have := (readIndex_eq_ok hd).2 ⟨w, r, hw, rfl, hdec, hr⟩
      simp only [readDigits, ha, ite_true, this]
      simp [hw]
    · have := (readNumber_eq_ok hd).2 ⟨w, r, hw, rfl, hl, hr⟩
      simp only [readDigits, ha, this]
      simp [hw]

/-- The token of a part of a string literal, `closed` by a quote or by an interpolation. -/
def partTok (first closed : Bool) (t : Text) : Tok :=
  match first, closed with
  | true, true => .str t
  | true, false => .strHead t
  | false, true => .strTail t
  | false, false => .strMid t

theorem readString_eq_ok {s s' : State} {first : Bool} {q : Nat} {c : Char} {cs : Text}
    {p : Piece} : readString s first q c cs = .ok (p, s') ↔ ∃ w t r, Body w t
      ∧ ((cs = w ++ '"' :: r ∧ p = .token (partTok first true t) (c :: w ++ ['"'])
          ∧ s' = s.past (w.length + 2))
        ∨ (cs = w ++ '{' :: r ∧ r.head? ≠ some '{'
          ∧ p = .token (partTok first false t) (c :: w ++ ['{'])
          ∧ s' = { s.past (w.length + 2) with opened := ⟨0, q⟩ :: s.opened })) := by
  constructor
  · intro h
    obtain ⟨w, r, hcs, hlen, hw, hs⟩ := scan_spec cs
    have htake : cs.take (scan 0 cs).length = w := by
      rw [← hlen]
      conv => lhs; rw [hcs]
      exact List.take_left
    rw [← hlen] at htake
    unfold readString at h
    simp only [← hlen, htake] at h
    split at h
    · rename_i hq
      rw [hq] at hs
      obtain ⟨v, rfl⟩ := hs
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      refine ⟨w, _, v, hw, .inl ⟨hcs, ?_, h.2.symm⟩⟩
      rw [← h.1]
      cases first <;> rfl
    · rename_i hq
      rw [hq] at hs
      obtain ⟨v, rfl, hv⟩ := hs
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      refine ⟨w, _, v, hw, .inr ⟨hcs, hv, ?_, h.2.symm⟩⟩
      rw [← h.1]
      cases first <;> rfl
    · cases h
    · cases h
    · cases h
  · rintro ⟨w, t, r, hw, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hr, rfl, rfl⟩⟩
    · have := scan_append (r := '"' :: r) hw (s := .quote) ⟨r, rfl⟩
      simp only [readString, this, List.take_left]
      cases first <;> rfl
    · have := scan_append (r := '{' :: r) hw (s := .brace) ⟨r, rfl, hr⟩
      simp only [readString, this, List.take_left]
      cases first <;> rfl

theorem readSpec_eq_ok {s s' : State} {cs : Text} {p : Piece} :
    readSpec s cs = .ok (p, s') ↔ ∃ (spec : Spec) (r : Text), cs = spec.text ++ r ∧ spec.Valid
      ∧ (∀ c ∈ spec.text, isSpecChar c) ∧ r.head? = some '}'
      ∧ p = .token (.format spec) (':' :: spec.text) ∧ s' = s.past (spec.text.length + 1) := by
  constructor
  · intro h
    unfold readSpec at h
    simp only at h
    split at h
    · rename_i hb
      split at h
      · rename_i spec hs
        obtain ⟨hv, ht⟩ := Spec.read_eq_some.1 hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨spec, cs.dropWhile isSpecChar, ?_, hv, ?_, hb, ?_, ?_⟩
        · rw [ht, List.takeWhile_append_dropWhile]
        · rw [ht]
          exact fun c hc => mem_takeWhile hc
        · rw [ht]
        · rw [ht]
      · cases h
    · cases h
  · rintro ⟨spec, r, rfl, hv, hc, hr, rfl, rfl⟩
    have hs : startsWith isSpecChar r = false := by
      cases r with
      | nil => rfl
      | cons d r =>
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        rfl
    simp [readSpec, takeWhile_run hc hs, dropWhile_run hc hs, hr, Spec.read_eq_some.2 ⟨hv, rfl⟩]

theorem readPunct_eq_ok {s s' : State} {cs : Text} {p : Piece} :
    readPunct s cs = .ok (p, s') ↔ ∃ q r, cs = q.text ++ r ∧ q.Longest (q.text ++ r)
      ∧ p = .token (.punct q) q.text ∧ s' = s.punct q := by
  constructor
  · intro h
    unfold readPunct at h
    split at h
    · rename_i q hq
      obtain ⟨⟨r, rfl⟩, hm⟩ := Punct.munch_eq_some.1 hq
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨q, r, rfl, ⟨⟨r, rfl⟩, hm⟩, h.1.symm, h.2.symm⟩
    · cases h
  · rintro ⟨q, r, rfl, hq, rfl, rfl⟩
    simp [readPunct, Punct.munch_eq_some.2 hq]

end Stilt.Lexical
