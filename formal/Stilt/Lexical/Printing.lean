import Stilt.Lexical.Stream

/-!
# Writing tokens

`render` writes tokens as a text, a space after each. `lex_render` shows that the
lexer reads that text back as the same tokens, so what a program means can't depend
on how its tokens are spaced. The tokens that can be written are those that some text
holds: each is well formed, and the parts of string literals nest.
-/

namespace Stilt.Lexical

/-- How a token is written. A string is written with an escape for each character that needs
one. -/
def Tok.write : Tok → Text
  | .lower w | .upper w | .int w | .float w => w
  | .wildcard => ['_']
  | .keyword k => k.text
  | .str t => '"' :: writeText t ++ ['"']
  | .strHead t => '"' :: writeText t ++ ['{']
  | .strMid t => '}' :: writeText t ++ ['{']
  | .strTail t => '}' :: writeText t ++ ['"']
  | .format s => ':' :: s.text
  | .punct p => p.text

/-- A token whose text is one that such a token can have. -/
def Tok.Valid : Tok → Prop
  | .lower w => IsWord w ∧ Word.of w = .lower
  | .upper w => IsWord w ∧ Word.of w = .upper
  | .int w => IsNumber .int w ∧ '_' ∉ w
  | .float w => IsNumber .float w ∧ '_' ∉ w
  | .format s => s.Valid ∧ ∀ c ∈ s.text, isSpecChar c
  | _ => True

/-- The brackets open in each interpolation, after a token `p`. -/
def bump (p : Punct) : List Nat → List Nat
  | [] => []
  | d :: ds => (if p.opens then d + 1 else if p.closes then d - 1 else d) :: ds

/-- Whether a token is a part of an interpolated string literal, or an operator or
punctuation, which `Nested` reads apart. -/
def Tok.isPlain : Tok → Bool
  | .strHead _ | .strMid _ | .strTail _ | .format _ | .punct _ => false
  | _ => true

/-- `Nested ds ts`: with interpolations open whose brackets are `ds`, the innermost first, the
parts of the string literals of `ts` nest, and no interpolation holds a `:` or a `}` that would
begin its format spec or end it. -/
inductive Nested : List Nat → List Tok → Prop where
  | nil : Nested [] []
  | plain {ds : List Nat} {t : Tok} {ts : List Tok} : t.isPlain → Nested ds ts →
      Nested ds (t :: ts)
  | punct {ds : List Nat} {p : Punct} {ts : List Tok} :
      (ds.head? = some 0 → p ≠ .colon ∧ p ≠ .rbrace) → Nested (bump p ds) ts →
      Nested ds (.punct p :: ts)
  | head {ds : List Nat} {t : Text} {ts : List Tok} : Nested (0 :: ds) ts →
      Nested ds (.strHead t :: ts)
  | mid {ds : List Nat} {t : Text} {ts : List Tok} : Nested (0 :: ds) ts →
      Nested (0 :: ds) (.strMid t :: ts)
  | tail {ds : List Nat} {t : Text} {ts : List Tok} : Nested ds ts →
      Nested (0 :: ds) (.strTail t :: ts)
  | formatMid {ds : List Nat} {s : Spec} {t : Text} {ts : List Tok} :
      Nested (0 :: ds) (.strMid t :: ts) → Nested (0 :: ds) (.format s :: .strMid t :: ts)
  | formatTail {ds : List Nat} {s : Spec} {t : Text} {ts : List Tok} :
      Nested (0 :: ds) (.strTail t :: ts) → Nested (0 :: ds) (.format s :: .strTail t :: ts)

/-- What is written after a token: a space, except after a format spec, whose `}` follows it. -/
def Tok.gap : Tok → Text
  | .format _ => []
  | _ => [' ']

/-- The text that writes some tokens. -/
def render (ts : List Tok) : Text := ts.flatMap fun t => t.write ++ t.gap

/-! ## Each token is read back -/

def depths (s : State) : List Nat := s.opened.map (·.depth)

theorem depths_punct (s : State) (p : Punct) : depths (s.punct p) = bump p (depths s) := by
  unfold depths State.punct bump
  cases s.opened with
  | nil => rfl
  | cons i is => simp only [List.map_cons]; split <;> (try split) <;> rfl

theorem atInterpolation_iff {s : State} : s.atInterpolation ↔ (depths s).head? = some 0 := by
  unfold State.atInterpolation depths
  cases s.opened <;> simp

theorem longest_space (p : Punct) (r : Text) : p.Longest (p.text ++ ' ' :: r) :=
  Punct.munch_eq_some.1 (by cases p <;> rfl)

theorem Digits.chars {d : Char → Bool} {w : Text} (hd : d ' ' = false) (h : Digits d w) :
    ' ' ∉ w := by
  have ne : ∀ {c : Char}, d c → ' ' ≠ c := by
    rintro c hc rfl
    rw [hd] at hc
    cases hc
  induction h with
  | one h => simpa using ne h
  | next h _ ih => simpa using ⟨ne h, ih⟩
  | sep h _ ih => simpa using ⟨ne h, ih⟩

theorem Decimal.no_space {w : Text} (h : Decimal w) : ' ' ∉ w := by
  rcases h with rfl | ⟨h, _⟩
  · decide
  · exact h.chars (by decide)

theorem Exponent.no_space {w : Text} (h : Exponent w) : ' ' ∉ w := by
  have plain : ∀ {v : Text}, Plain v → ' ' ∉ v := fun h hm => absurd (h.2 _ hm) (by decide)
  cases h with
  | plain hm h => rcases hm with rfl | rfl <;> simpa using plain h
  | signed hm hs h =>
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl <;> simpa using plain h

theorem IsNumber.no_space {k : NumberKind} {w : Text} (h : IsNumber k w) : ' ' ∉ w := by
  cases h with
  | decimal h => exact h.no_space
  | @based p d w hp h =>
    have hd : d ' ' = false ∧ ' ' ≠ p := by
      unfold baseOf at hp
      repeat' split at hp
      all_goals first | (cases hp; subst_vars; decide) | cases hp
    simpa using ⟨hd.2, h.chars hd.1⟩
  | fraction hi hf => simpa using ⟨hi.no_space, hf.chars (by decide)⟩
  | exponent hi he => simpa using ⟨hi.no_space, he.no_space⟩
  | both hi hf he => simpa using ⟨hi.no_space, hf.chars (by decide), he.no_space⟩

theorem longestNumber_space {k : NumberKind} {w : Text} (h : IsNumber k w) (r : Text) :
    LongestNumber k w (' ' :: r) := by
  refine ⟨h, fun k' v hv hp => ?_⟩
  rcases Nat.lt_or_ge w.length v.length with hl | hl
  · exfalso
    obtain ⟨x, hx⟩ := hp
    rcases List.append_eq_append_iff.1 hx with ⟨z, hz, _⟩ | ⟨z, hz, hz'⟩
    · rw [hz] at hl; simp at hl; omega
    · cases z with
      | nil => rw [hz] at hl; simp at hl
      | cons c z =>
        simp only [List.cons_append, List.cons.injEq] at hz'
        exact hv.no_space (by rw [hz, ← hz'.1]; simp)
  · exact hl

theorem filter_underscore {w : Text} (h : '_' ∉ w) : w.filter (· != '_') = w := by
  rw [List.filter_eq_self]
  rintro c hc
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact h hc

/-- A space ends every token but a format spec, whose `}` ends it. -/
theorem reads_plain {s : State} {t : Tok} (hp : t.isPlain) (hv : t.Valid)
    (hs : s.afterDot = false) (r : Text) :
    Reads s (.token t t.write) (' ' :: r) (s.past t.write.length) := by
  have hr : startsWith isWordChar (' ' :: r) = false := rfl
  cases t with
  | lower w => exact .word hv.1 hr (by simp [wordTok, hv.2, Tok.write])
  | upper w => exact .word hv.1 hr (by simp [wordTok, hv.2, Tok.write])
  | wildcard => exact .word ⟨'_', [], rfl, by decide, by simp⟩ hr (by decide)
  | keyword k =>
    exact .word (by cases k <;> exact ⟨_, _, rfl, by decide, by decide⟩) hr
      (by unfold wordTok; rw [show Word.of (Tok.keyword k).write = .keyword k from
        Word.of_keyword.2 rfl])
  | int w =>
    have := Reads.number (s := s) hs (longestNumber_space hv.1 r) hr
    simpa [numberTok, filter_underscore hv.2, Tok.write] using this
  | float w =>
    have := Reads.number (s := s) hs (longestNumber_space hv.1 r) hr
    simpa [numberTok, filter_underscore hv.2, Tok.write] using this
  | str w =>
    have := Reads.string (s := s) (r := ' ' :: r) (writeText_body w)
    simpa [Tok.write] using this
  | _ => cases hp

theorem lexes_space {s : State} {r : Text} {ps : List Piece} (h : Lexes (s.past 1) r ps) :
    Lexes s (' ' :: r) (.blank ' ' :: ps) := .piece (.blank (.inl rfl)) h

theorem tokens_space (t : Tok) (w : Text) (ps : List Piece) :
    tokens (.token t w :: .blank ' ' :: ps) = t :: tokens ps := rfl

theorem depths_past (s : State) (n : Nat) : depths (s.past n) = depths s := rfl

theorem depths_cons {s : State} {ds : List Nat} (h : depths s = 0 :: ds) :
    ∃ i is, s.opened = i :: is ∧ i.depth = 0 ∧ is.map (·.depth) = ds := by
  unfold depths at h
  cases ho : s.opened with
  | nil => rw [ho] at h; cases h
  | cons i is =>
    rw [ho] at h
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨i, is, rfl, h.1, h.2⟩

theorem render_cons (t : Tok) (ts : List Tok) : render (t :: ts) = t.write ++ (t.gap ++ render ts) := by
  simp [render]

/-- Pieces that are tokens and spaces alone. -/
def Bare (ps : List Piece) : Prop := ∀ p ∈ ps, p = .blank ' ' ∨ ∃ t w, p = .token t w

/-- The text that writes some tokens is read as those tokens. -/
theorem lexes_render {ds : List Nat} {ts : List Tok} (h : Nested ds ts) :
    (∀ t ∈ ts, t.Valid) → ∀ s : State, depths s = ds → s.afterDot = false →
      ∃ ps, Lexes s (render ts) ps ∧ tokens ps = ts ∧ Bare ps := by
  have spaced : ∀ {t : Tok} {ts : List Tok} {s s' : State}, t.gap = [' '] →
      Reads s (.token t t.write) (' ' :: render ts) s' →
      (∃ ps, Lexes (s'.past 1) (render ts) ps ∧ tokens ps = ts ∧ Bare ps) →
      ∃ ps, Lexes s (render (t :: ts)) ps ∧ tokens ps = t :: ts ∧ Bare ps := by
    rintro t ts s s' hg hr ⟨ps, hl, rfl, hb⟩
    refine ⟨.token t t.write :: .blank ' ' :: ps, ?_, rfl, by simpa [Bare] using hb⟩
    rw [render_cons, hg]
    exact .piece hr (lexes_space hl)
  have formatted : ∀ {ds : List Nat} {f : Spec} {ts : List Tok}, (render ts).head? = some '}' →
      (Tok.format f).Valid → (∀ s : State, depths s = 0 :: ds → s.afterDot = false →
        ∃ ps, Lexes s (render ts) ps ∧ tokens ps = ts ∧ Bare ps) →
      ∀ s : State, depths s = 0 :: ds →
        ∃ ps, Lexes s (render (.format f :: ts)) ps ∧ tokens ps = .format f :: ts ∧ Bare ps := by
    intro ds f ts hb hv ih s hs
    obtain ⟨ps, hl, rfl, hbare⟩ := ih (s.past (f.text.length + 1)) hs rfl
    refine ⟨.token (.format f) (Tok.format f).write :: ps, ?_, rfl, by simpa [Bare] using hbare⟩
    rw [render_cons]
    exact .piece (.format (atInterpolation_iff.2 (by rw [hs]; rfl)) hv.1 hv.2 hb) hl
  induction h with
  | nil =>
    intro _ s hs _
    exact ⟨[], .done (by simpa [depths] using hs), rfl, by simp [Bare]⟩
  | plain hp _ ih =>
    intro hv s hs hd
    refine spaced ?_ (reads_plain hp (hv _ (by simp)) hd _)
      (ih (fun t ht => hv t (by simp [ht])) _ hs rfl)
    revert hp
    cases ‹Tok› <;> simp [Tok.isPlain, Tok.gap]
  | @punct ds p ts hi _ ih =>
    intro hv s hs hd
    refine spaced rfl (.punct (longest_space p _) (by simp) fun ha => ?_)
      (ih (fun t ht => hv t (by simp [ht])) _ ?_ rfl)
    · rw [atInterpolation_iff, hs] at ha
      exact hi ha
    · rw [depths_past, depths_punct, hs]
  | head _ ih =>
    intro hv s hs hd
    exact spaced rfl (.head (writeText_body _) (by simp))
      (ih (fun t ht => hv t (by simp [ht])) _ (by simpa [depths, State.past] using hs) rfl)
  | mid _ ih =>
    intro hv s hs hd
    obtain ⟨i, is, ho, h0, hds⟩ := depths_cons hs
    exact spaced rfl (.mid ho h0 (writeText_body _) (by simp))
      (ih (fun t ht => hv t (by simp [ht])) _ (by simpa [depths, State.past] using hds) rfl)
  | tail _ ih =>
    intro hv s hs hd
    obtain ⟨i, is, ho, h0, hds⟩ := depths_cons hs
    exact spaced rfl (.tail ho h0 (writeText_body _))
      (ih (fun t ht => hv t (by simp [ht])) _ (by simpa [depths, State.past] using hds) rfl)
  | formatMid _ ih =>
    intro hv s hs _
    exact formatted rfl (hv _ (by simp)) (ih fun t ht => hv t (by simp_all)) s hs
  | formatTail _ ih =>
    intro hv s hs _
    exact formatted rfl (hv _ (by simp)) (ih fun t ht => hv t (by simp_all)) s hs

/-! ## Each text's tokens can be written -/

abbrev bare (w : Text) : Text := w.filter (· != '_')

theorem Digits.bare {d : Char → Bool} (hd : d '_' = false) {w : Text} (h : Digits d w) :
    Digits d (bare w) := by
  have ne : ∀ {c : Char}, d c → (c != '_') = true := by
    intro c hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    rw [hd] at hc
    cases hc
  induction h with
  | one h => simpa [Lexical.bare, ne h] using Digits.one h
  | next h _ ih => simpa [Lexical.bare, ne h] using Digits.next h ih
  | sep h _ ih => simpa [Lexical.bare, ne h] using Digits.next h ih

theorem Decimal.bare {w : Text} (h : Decimal w) : Decimal (bare w) := by
  rcases h with rfl | ⟨h, h0⟩
  · exact .inl rfl
  · refine .inr ⟨h.bare (by decide), ?_⟩
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
    have hc : (c != '_') = true := by
      have := h.head
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact absurd this (by decide)
    simpa [Lexical.bare, hc] using h0

theorem Exponent.bare {w : Text} (h : Exponent w) : bare w = w := by
  apply filter_underscore
  have plain : ∀ {v : Text}, Plain v → '_' ∉ v := fun h hm => absurd (h.2 _ hm) (by decide)
  cases h with
  | plain hm h => rcases hm with rfl | rfl <;> simpa using plain h
  | signed hm hs h =>
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl <;> simpa using plain h

/-- A number's digits without their `_` are the number written without them. -/
theorem IsNumber.bare {k : NumberKind} {w : Text} (h : IsNumber k w) : IsNumber k (bare w) := by
  cases h with
  | decimal h => exact .decimal h.bare
  | @based p d w hp h =>
    have hp' : (p != '_') = true := by
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      rw [show baseOf '_' = none by decide] at hp
      cases hp
    have := IsNumber.based hp (h.bare (baseOf_underscore hp))
    simpa [Lexical.bare, hp'] using this
  | fraction hi hf =>
    have := IsNumber.fraction hi.bare (hf.bare (by decide))
    simpa [Lexical.bare] using this
  | exponent hi he =>
    have := IsNumber.exponent hi.bare he
    rw [← he.bare] at this
    simpa [Lexical.bare] using this
  | both hi hf he =>
    have := IsNumber.both hi.bare (hf.bare (by decide)) he
    rw [← he.bare] at this
    simpa [Lexical.bare] using this

theorem numberTok_valid {k : NumberKind} {w : Text} (h : IsNumber k w) :
    (numberTok k w).Valid ∧ (numberTok k w).isPlain := by
  have hm : '_' ∉ bare w := by simp [bare]
  cases k <;> exact ⟨⟨h.bare, hm⟩, rfl⟩

theorem wordTok_valid {w : Text} {t : Tok} (hw : IsWord w) (h : wordTok w = some t) :
    t.Valid ∧ t.isPlain := by
  unfold wordTok at h
  split at h <;> cases h
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨⟨hw, ‹_›⟩, rfl⟩
  · exact ⟨⟨hw, ‹_›⟩, rfl⟩

theorem Reads.valid {s s' : State} {t : Tok} {w r : Text} (h : Reads s (.token t w) r s') :
    t.Valid := by
  cases h with
  | word hw _ ht => exact (wordTok_valid hw ht).1
  | number _ hl _ => exact (numberTok_valid hl.1).1
  | index _ hd _ => exact (numberTok_valid (.decimal hd)).1
  | format _ hv hs _ => exact ⟨hv, hs⟩
  | _ => trivial

/-- Every token of a text is one that `Tok.write` writes. -/
theorem Lexes.valid {s : State} {cs : Text} {ps : List Piece} (h : Lexes s cs ps) :
    ∀ t ∈ tokens ps, t.Valid := by
  induction h with
  | done => intro t ht; cases ht
  | @piece _ _ p _ ps hr _ ih =>
    intro t ht
    cases p with
    | token u w =>
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hr.valid
      · exact ih t ht
    | _ => exact ih t ht

/-- In an interpolation, outside its brackets, a `}` begins the next part of the literal. -/
theorem Lexes.closes {s : State} {v : Text} {ps : List Piece} (h : Lexes s ('}' :: v) ps)
    (hs : s.atInterpolation) : ∃ t ts, tokens ps = t :: ts
      ∧ ((∃ w, t = .strMid w) ∨ ∃ w, t = .strTail w) := by
  generalize hx : '}' :: v = x at h
  cases h with
  | done _ => cases hx
  | @piece _ s' p r ps hr _ =>
    have hn := next_complete hx hr
    obtain ⟨i, is, ho, hd⟩ := atInterpolation_eq hs
    have hw : isWordStart '}' = false := by decide
    have hc : next s '}' v = readString { s with opened := is } false i.quote '}' v := by
      simp [next, ho, hd, hw]
    rw [hc, readString_eq_ok] at hn
    obtain ⟨w, t, r', _, ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩⟩ := hn
    · exact ⟨_, _, rfl, .inr ⟨t, rfl⟩⟩
    · exact ⟨_, _, rfl, .inl ⟨t, rfl⟩⟩

/-- The parts of a text's string literals nest. -/
theorem Lexes.nested {s : State} {cs : Text} {ps : List Piece} (h : Lexes s cs ps) :
    Nested (depths s) (tokens ps) := by
  induction h with
  | done ho => simpa [depths, ho, tokens] using Nested.nil
  | @piece s s' p r ps hr hl ih =>
    cases hr with
    | blank _ | newline _ | comment _ _ => exact ih
    | word hw _ ht => exact .plain (wordTok_valid hw ht).2 ih
    | number _ hn _ => exact .plain (numberTok_valid hn.1).2 ih
    | index _ hd _ => exact .plain (numberTok_valid (.decimal hd)).2 ih
    | punct _ _ hi =>
      rw [depths_punct] at ih
      exact .punct (fun ha => hi (atInterpolation_iff.2 ha)) ih
    | string _ => exact .plain rfl ih
    | head _ _ => exact .head ih
    | @format spec _ ha _ _ hb =>
      obtain ⟨i, is, ho, hd⟩ := atInterpolation_eq ha
      have hds : depths s = 0 :: is.map (·.depth) := by simp [depths, ho, hd]
      cases r with
      | nil => cases hb
      | cons c v =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        obtain ⟨t, ts, ht, hkind⟩ := hl.closes (atInterpolation_iff.2 (by
          rw [depths_past, hds]; rfl))
        rw [depths_past, hds, ht] at ih
        change Nested (depths s) (.format spec :: tokens ps)
        rw [hds, ht]
        rcases hkind with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact .formatMid ih
        · exact .formatTail ih
    | @mid i is w t r ho hd _ _ =>
      have hds : depths s = 0 :: is.map (·.depth) := by simp [depths, ho, hd]
      rw [hds]
      exact .mid (by simpa [depths, State.past, tokens] using ih)
    | @tail i is w t r ho hd _ =>
      have hds : depths s = 0 :: is.map (·.depth) := by simp [depths, ho, hd]
      rw [hds]
      exact .tail (by simpa [depths, State.past, tokens] using ih)

/-- Writing a text's tokens with a space after each gives a text with the same tokens: how a
program is spaced says nothing (lexical.whitespace). -/
theorem lex_render {cs : Text} {ps : List Piece} (h : Lexes {} cs ps) :
    ∃ qs, Lexes {} (render (tokens ps)) qs ∧ tokens qs = tokens ps :=
  let ⟨qs, hl, ht, _⟩ := lexes_render h.nested h.valid {} rfl rfl
  ⟨qs, hl, ht⟩

end Stilt.Lexical
