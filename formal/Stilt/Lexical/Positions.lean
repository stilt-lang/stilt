import Stilt.Lexical.Agreement

/-!
# The places of tokens

The parser reads tokens with their lines, since newlines end statements, and with
their offsets, where errors are reported. `place` counts both along the pieces.
-/

namespace Stilt.Lexical

/-- A token where it stands: how many characters and how many newlines come before it, and how
many characters it takes. -/
structure Placed where
  tok : Tok
  offset : Nat
  length : Nat
  line : Nat
  deriving DecidableEq, Repr

/-- Where a token ends. -/
def Placed.stop (t : Placed) : Nat := t.offset + t.length

/-- The tokens among pieces that `offset` characters and `line` newlines come before. -/
def place : (offset line : Nat) → List Piece → List Placed
  | _, _, [] => []
  | o, l, .token t w :: ps => ⟨t, o, w.length, l⟩ :: place (o + w.length) l ps
  | o, l, .newline :: ps => place (o + 1) (l + 1) ps
  | o, l, .blank _ :: ps => place (o + 1) l ps
  | o, l, .comment w :: ps => place (o + (w.length + 2)) l ps

theorem place_tokens (o l : Nat) (ps : List Piece) :
    (place o l ps).map Placed.tok = tokens ps := by
  induction ps generalizing o l with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [place, tokens, ih]

theorem Digits.no_newline {d : Char → Bool} {w : Text} (hd : d '\n' = false) (h : Digits d w) :
    '\n' ∉ w := by
  have ne : ∀ {c : Char}, d c → '\n' ≠ c := by
    rintro c hc rfl
    rw [hd] at hc
    cases hc
  induction h with
  | one h => simpa using ne h
  | next h _ ih => simpa using ⟨ne h, ih⟩
  | sep h _ ih => simpa using ⟨ne h, ih⟩

theorem Decimal.no_newline {w : Text} (h : Decimal w) : '\n' ∉ w := by
  rcases h with rfl | ⟨h, _⟩
  · decide
  · exact h.no_newline (by decide)

theorem Exponent.no_newline {w : Text} (h : Exponent w) : '\n' ∉ w := by
  have plain : ∀ {v : Text}, Plain v → '\n' ∉ v := fun h hm => absurd (h.2 _ hm) (by decide)
  cases h with
  | plain hm h => rcases hm with rfl | rfl <;> simpa using plain h
  | signed hm hs h =>
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl <;> simpa using plain h

theorem IsNumber.no_newline {k : NumberKind} {w : Text} (h : IsNumber k w) : '\n' ∉ w := by
  cases h with
  | decimal h => exact h.no_newline
  | @based p d w hp h =>
    have hd : d '\n' = false ∧ '\n' ≠ p := by
      unfold baseOf at hp
      repeat' split at hp
      all_goals first | (cases hp; subst_vars; decide) | cases hp
    simpa using ⟨hd.2, h.no_newline hd.1⟩
  | fraction hi hf => simpa using ⟨hi.no_newline, hf.no_newline (by decide)⟩
  | exponent hi he => simpa using ⟨hi.no_newline, he.no_newline⟩
  | both hi hf he => simpa using ⟨hi.no_newline, hf.no_newline (by decide), he.no_newline⟩

/-- No token but a string literal's part could hold a newline, and none of those does: a string
literal closes on its line (lexical.string-literals). -/
theorem Body.no_newline {w t : Text} (h : Body w t) : '\n' ∉ w := by
  induction h with
  | nil => simp
  | char _ _ _ hn _ ih => simpa using ⟨fun e => hn e.symm, ih⟩
  | escape he _ ih =>
    simp only [List.mem_append, not_or]
    refine ⟨?_, ih⟩
    cases he with
    | simple h =>
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl
      · exact absurd hm (by decide)
      · rw [show simpleEscape '\n' = none by decide] at h
        cases h
    | unicode hd =>
      intro hm
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm | hm | hm
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · exact absurd (hd.hex _ hm) (by decide)
      · exact absurd hm (by decide)

theorem isWordChar_newline {w : Text} (h : ∀ c ∈ w, isWordChar c) : '\n' ∉ w :=
  fun hm => absurd (h _ hm) (by decide)

/-- Every token is on one line. -/
theorem Reads.no_newline {s s' : State} {t : Tok} {w r : Text} (h : Reads s (.token t w) r s') :
    '\n' ∉ w := by
  cases h with
  | word hw _ _ => exact isWordChar_newline hw.all
  | number _ hl _ => exact hl.1.no_newline
  | index _ hd _ => exact hd.no_newline
  | @punct p _ _ _ => cases p <;> decide
  | string hb => simpa using hb.no_newline
  | head hb _ => simpa using hb.no_newline
  | format _ _ hs _ =>
    intro hm
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · exact absurd hm (by decide)
    · exact absurd (hs _ hm) (by decide)
  | mid _ _ hb _ => simpa using hb.no_newline
  | tail _ _ hb => simpa using hb.no_newline

/-- A token stands where the text writes it: `offset` characters and `line` newlines come before
its text, which is `length` characters long. -/
theorem place_spec {s : State} {cs : Text} {ps : List Piece} (h : Lexes s cs ps) (o l : Nat) :
    ∀ t ∈ place o l ps, ∃ u w v, cs = u ++ w ++ v ∧ .token t.tok w ∈ ps ∧ w.length = t.length
      ∧ t.offset = o + u.length ∧ t.line = l + u.count '\n' := by
  induction h generalizing o l with
  | done => simp [place]
  | @piece s s' p r ps hr _ ih =>
    intro t ht
    have step : ∀ o' l', t ∈ place o' l' ps → o' = o + p.text.length →
        l' = l + p.text.count '\n' → ∃ u w v, p.text ++ r = u ++ w ++ v
          ∧ .token t.tok w ∈ p :: ps ∧ w.length = t.length ∧ t.offset = o + u.length
          ∧ t.line = l + u.count '\n' := by
      rintro o' l' ht rfl rfl
      obtain ⟨u, w, v, rfl, hm, hw, ho, hl⟩ := ih _ _ t ht
      refine ⟨p.text ++ u, w, v, by simp, .tail _ hm, hw, ?_, ?_⟩
      · rw [ho, List.length_append, Nat.add_assoc]
      · rw [hl, List.count_append, Nat.add_assoc]
    cases p with
    | token t' w =>
      simp only [place, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], w, r, rfl, .head _, rfl, rfl, rfl⟩
      · exact step _ _ ht rfl (by simp [Piece.text, List.count_eq_zero.2 hr.no_newline])
    | newline => exact step (o + 1) (l + 1) (by simpa [place] using ht) rfl rfl
    | blank c =>
      refine step (o + 1) l (by simpa [place] using ht) rfl ?_
      cases hr with
      | blank hc => rcases hc with rfl | rfl <;> rfl
    | comment w =>
      refine step (o + (w.length + 2)) l (by simpa [place] using ht) (by simp [Piece.text]) ?_
      cases hr with
      | comment hw _ =>
        have : '\n' ∉ w := fun hm => hw _ hm rfl
        simp [Piece.text, List.count_eq_zero.2 this]

/-- Tokens are placed in the order of the text: each ends before the next begins, and no later
one is on an earlier line. -/
theorem place_ordered (o l : Nat) (ps : List Piece) :
    (∀ t ∈ place o l ps, o ≤ t.offset ∧ l ≤ t.line)
      ∧ (place o l ps).Pairwise fun a b => a.stop ≤ b.offset ∧ a.line ≤ b.line := by
  induction ps generalizing o l with
  | nil => simp [place]
  | cons p ps ih =>
    have weaken : ∀ o' l', o ≤ o' → l ≤ l' →
        ∀ t ∈ place o' l' ps, o ≤ t.offset ∧ l ≤ t.line := by
      intro o' l' ho hl t ht
      have := (ih o' l').1 t ht
      omega
    cases p with
    | token t w =>
      simp only [place, List.mem_cons, List.pairwise_cons]
      refine ⟨?_, ?_, (ih _ _).2⟩
      · rintro t (rfl | ht)
        · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · exact weaken _ _ (by omega) (Nat.le_refl _) t ht
      · intro b hb
        exact (ih _ _).1 b hb
    | newline => exact ⟨weaken _ _ (by omega) (by omega), (ih _ _).2⟩
    | blank c => exact ⟨weaken _ _ (by omega) (Nat.le_refl _), (ih _ _).2⟩
    | comment w => exact ⟨weaken _ _ (by omega) (Nat.le_refl _), (ih _ _).2⟩

end Stilt.Lexical
