import Stilt.Lexical.Comments
import Stilt.Lexical.Positions

/-!
# What a comment says changes nothing

A text whose comment is changed for another has the same tokens on the same lines
(`comment_text_free`). So a test annotation, which is a comment that begins with `~`, is to the
language what any other comment is.
-/

namespace Stilt.Lexical

/-! ## No token holds the start of a comment -/

theorem Digits.no_slash {d : Char → Bool} {w : Text} (hd : d '/' = false) (h : Digits d w) :
    '/' ∉ w := by
  have ne : ∀ {c : Char}, d c → '/' ≠ c := by
    rintro c hc rfl
    rw [hd] at hc
    cases hc
  induction h with
  | one h => simpa using ne h
  | next h _ ih => simpa using ⟨ne h, ih⟩
  | sep h _ ih => simpa using ⟨ne h, ih⟩

theorem Decimal.no_slash {w : Text} (h : Decimal w) : '/' ∉ w := by
  rcases h with rfl | ⟨h, _⟩
  · decide
  · exact h.no_slash (by decide)

theorem Exponent.no_slash {w : Text} (h : Exponent w) : '/' ∉ w := by
  have plain : ∀ {v : Text}, Plain v → '/' ∉ v := fun h hm => absurd (h.2 _ hm) (by decide)
  cases h with
  | plain hm h => rcases hm with rfl | rfl <;> simpa using plain h
  | signed hm hs h =>
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl <;> simpa using plain h

theorem IsNumber.no_slash {k : NumberKind} {w : Text} (h : IsNumber k w) : '/' ∉ w := by
  cases h with
  | decimal h => exact h.no_slash
  | @based p d w hp h =>
    have hd : d '/' = false ∧ '/' ≠ p := by
      unfold baseOf at hp
      repeat' split at hp
      all_goals first | (cases hp; subst_vars; decide) | cases hp
    simpa using ⟨hd.2, h.no_slash hd.1⟩
  | fraction hi hf => simpa using ⟨hi.no_slash, hf.no_slash (by decide)⟩
  | exponent hi he => simpa using ⟨hi.no_slash, he.no_slash⟩
  | both hi hf he => simpa using ⟨hi.no_slash, hf.no_slash (by decide), he.no_slash⟩

theorem Punct.one_slash (q : Punct) : q.text.count '/' ≤ 1 := by
  have : ∀ q ∈ Punct.all, q.text.count '/' ≤ 1 := by decide +kernel
  exact this q (Punct.mem_all q)

/-- What begins a text and doesn't hold a comment's start begins the text with another comment. -/
theorem prefix_swap {u z w v : Text} (hu : u.count '/' ≤ 1) (h : u <+: z ++ '/' :: '/' :: w) :
    u <+: z ++ '/' :: '/' :: v := by
  by_cases hl : u.length ≤ (z ++ ['/']).length
  · have h₁ : u <+: z ++ ['/'] := List.prefix_of_prefix_length_le h ⟨'/' :: w, by simp⟩ hl
    exact h₁.trans ⟨'/' :: v, by simp⟩
  · have h₂ : z ++ ['/', '/'] <+: u :=
      List.prefix_of_prefix_length_le ⟨w, by simp⟩ h (by simp at hl ⊢; omega)
    obtain ⟨b, rfl⟩ := h₂
    simp at hu
    omega

/-- The rules read a piece alike before two comments. -/
theorem Reads.swap {s s' : State} {p : Piece} {z w : Text} (v : Text)
    (h : Reads s p (z ++ '/' :: '/' :: w) s') : Reads s p (z ++ '/' :: '/' :: v) s' := by
  have starts (q : Char → Bool) : startsWith q (z ++ '/' :: '/' :: v)
      = startsWith q (z ++ '/' :: '/' :: w) := by cases z <;> rfl
  have head : (z ++ '/' :: '/' :: v).head? = (z ++ '/' :: '/' :: w).head? := by cases z <;> rfl
  generalize hr : z ++ '/' :: '/' :: w = r at h
  cases h with
  | blank h => exact .blank h
  | newline h => exact .newline h
  | comment hw he =>
    refine .comment hw ?_
    subst hr
    cases z with
    | nil => simp [EndsLine] at he
    | cons c z => simp [EndsLine] at he ⊢; exact he
  | word hw hs ht => exact .word hw (by rw [starts, hr, hs]) ht
  | number hd hn hs =>
    refine .number hd ⟨hn.1, fun k u hk hu => hn.2 k u hk ?_⟩ (by rw [starts, hr, hs])
    rw [← hr, ← List.append_assoc]
    rw [← List.append_assoc] at hu
    exact prefix_swap (by simp [List.count_eq_zero.2 hk.no_slash]) hu
  | index hd hw hs => exact .index hd hw (by rw [starts, hr, hs])
  | punct hl hc hi =>
    refine .punct ⟨List.prefix_append _ _, fun q hq => hl.2 q ?_⟩ (by rw [head, hr]; exact hc) hi
    rw [← hr, ← List.append_assoc]
    rw [← List.append_assoc] at hq
    exact prefix_swap q.one_slash hq
  | string hb => exact .string hb
  | head hb hh => exact .head hb (by rw [head, hr]; exact hh)
  | format hi hv hc hh => exact .format hi hv hc (by rw [head, hr]; exact hh)
  | mid ho hd hb hh => exact .mid ho hd hb (by rw [head, hr]; exact hh)
  | tail ho hd hb => exact .tail ho hd hb

/-! ## What the lexer has read before doesn't matter -/

/-- Two states that the rules can't tell apart: only their places in the text may differ. -/
structure State.Like (s t : State) : Prop where
  dot : s.afterDot = t.afterDot
  depths : s.opened.map (·.depth) = t.opened.map (·.depth)

namespace State.Like

variable {s t : State}

theorem past (h : s.Like t) (n m : Nat) : (s.past n).Like (t.past m) := ⟨rfl, h.depths⟩

theorem inside (h : s.Like t) : s.atInterpolation = t.atInterpolation := by
  have := h.depths
  unfold State.atInterpolation
  cases hs : s.opened <;> cases ht : t.opened <;> simp_all

theorem none (h : s.Like t) (hs : s.opened = []) : t.opened = [] := by
  have := h.depths
  simpa [hs] using this.symm

theorem some (h : s.Like t) {i : Interpolation} {is : List Interpolation}
    (hs : s.opened = i :: is) : ∃ j js, t.opened = j :: js ∧ j.depth = i.depth
      ∧ is.map (·.depth) = js.map (·.depth) := by
  have := h.depths
  cases ht : t.opened with
  | nil => simp [hs, ht] at this
  | cons j js =>
    simp only [hs, ht, List.map_cons, List.cons.injEq] at this
    exact ⟨j, js, rfl, this.1.symm, this.2⟩

theorem punct (h : s.Like t) (p : Punct) : (s.punct p).Like (t.punct p) := by
  refine ⟨rfl, ?_⟩
  cases hs : s.opened with
  | nil => simp [State.punct, hs, h.none hs]
  | cons i is =>
    obtain ⟨j, js, ht, hj, hjs⟩ := h.some hs
    simp only [State.punct, hs, ht]
    split
    · simp [hj, hjs]
    · split <;> simp [hj, hjs]

end State.Like

theorem Reads.like {s t s' : State} {p : Piece} {r : Text} (h : Reads s p r s') (hl : s.Like t) :
    ∃ t', Reads t p r t' ∧ s'.Like t' := by
  cases h with
  | blank h => exact ⟨_, .blank h, hl.past _ _⟩
  | newline h => exact ⟨_, .newline (hl.none h), hl.past _ _⟩
  | comment hw he => exact ⟨_, .comment hw he, hl.past _ _⟩
  | word hw hs ht => exact ⟨_, .word hw hs ht, hl.past _ _⟩
  | number hd hn hs => exact ⟨_, .number (hl.dot ▸ hd) hn hs, hl.past _ _⟩
  | index hd hw hs => exact ⟨_, .index (hl.dot ▸ hd) hw hs, hl.past _ _⟩
  | punct hp hc hi => exact ⟨_, .punct hp hc (hl.inside ▸ hi), hl.punct _⟩
  | string hb => exact ⟨_, .string hb, hl.past _ _⟩
  | head hb hh => exact ⟨_, .head hb hh, rfl, by simp [hl.depths]⟩
  | format hi hv hc hh => exact ⟨_, .format (hl.inside ▸ hi) hv hc hh, hl.past _ _⟩
  | mid ho hd hb hh =>
    obtain ⟨j, js, ht, hj, hjs⟩ := hl.some ho
    exact ⟨_, .mid ht (hj.trans hd) hb hh, rfl, by simp [hjs]⟩
  | tail ho hd hb =>
    obtain ⟨j, js, ht, hj, hjs⟩ := hl.some ho
    exact ⟨_, .tail ht (hj.trans hd) hb, rfl, hjs⟩

theorem Lexes.like {s t : State} {cs : Text} {ps : List Piece} (h : Lexes s cs ps)
    (hl : s.Like t) : Lexes t cs ps := by
  induction h generalizing t with
  | done h => exact .done (hl.none h)
  | piece hr _ ih =>
    obtain ⟨t', ht, hl⟩ := hr.like hl
    exact .piece ht (ih hl)

/-! ## A comment for another -/

theorem Lexes.swap {s : State} {cs w v : Text} {a b : List Piece}
    (h : Lexes s cs (a ++ .comment w :: b)) (hv : ∀ c ∈ v, c ≠ '\n') :
    Lexes s ((a ++ .comment v :: b).flatMap Piece.text) (a ++ .comment v :: b) := by
  induction a generalizing s cs with
  | nil =>
    cases h with
    | piece hr hl =>
      have ht := hl.text
      cases hr with
      | comment _ he =>
        refine .piece (s' := s.past (v.length + 2)) (.comment hv ?_) ?_
        · subst ht
          exact he
        · subst ht
          exact hl.like ⟨rfl, rfl⟩
  | cons p a ih =>
    cases h with
    | piece hr hl =>
      have ht := hl.text
      refine .piece (r := (a ++ .comment v :: b).flatMap Piece.text) ?_ (ih hl)
      subst ht
      simp only [List.append_eq, List.flatMap_append, List.flatMap_cons, Piece.text,
        List.cons_append] at hr ⊢
      exact hr.swap _

/-- **What a comment says changes nothing.** A text with another comment in place of one has the
same tokens, on the same lines (lexical.line-comments). A test annotation is such a comment, whose
text begins with `~`, so the file has the tokens that it would have with an ordinary comment there
(lexical.annotations). -/
theorem comment_text_free {cs w v : Text} {a b : List Piece}
    (h : lex cs = (a ++ .comment w :: b, none)) (hv : ∀ c ∈ v, c ≠ '\n') :
    ∃ cs', lex cs' = (a ++ .comment v :: b, none) ∧ (placed cs').map (fun t => (t.tok, t.line))
      = (placed cs).map (fun t => (t.tok, t.line)) := by
  refine ⟨_, lexes_iff.2 ((lexes_iff.1 h).swap hv), ?_⟩
  have hl : lex ((a ++ .comment v :: b).flatMap Piece.text) = _ :=
    lexes_iff.2 ((lexes_iff.1 h).swap hv)
  have free (ps : List Piece) : ∀ o o' l, (place o l ps).map (fun t => (t.tok, t.line))
      = (place o' l ps).map (fun t => (t.tok, t.line)) := by
    induction ps with
    | nil => intros; rfl
    | cons p ps ih =>
      intro o o' l
      cases p <;> simp only [place, List.map_cons] <;> first | exact ih _ _ _ | rw [ih]
  have both (a : List Piece) : ∀ o o' l,
      (place o l (a ++ .comment v :: b)).map (fun t => (t.tok, t.line))
        = (place o' l (a ++ .comment w :: b)).map (fun t => (t.tok, t.line)) := by
    induction a with
    | nil => exact fun o o' l => free b _ _ l
    | cons p a ih =>
      intro o o' l
      cases p <;> simp only [place, List.cons_append, List.map_cons] <;>
        first | exact ih _ _ _ | rw [ih]
  simp only [placed, hl, h]
  exact both a 0 0 1

end Stilt.Lexical
