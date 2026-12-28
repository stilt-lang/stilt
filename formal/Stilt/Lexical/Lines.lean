import Stilt.Lexical.Faults
import Stilt.Lexical.Positions

/-!
# A text by lines

No token and no comment holds a newline, and a string literal closes on its line
(lexical.string-literals), so the lexer starts each line afresh: what it reads there doesn't
depend on the lines before (`Lexed.line`). A line that holds a doc comment alone has no token and
no lexical error (`Lexed.docLine`), and one that begins with a word has that word's token
(`Lexed.wordLine`).
-/

namespace Stilt.Lexical

/-- What `lex` gives: the pieces of a text up to its end or to its first lexical error. -/
inductive Lexed : State → Text → List Piece → Option Fault → Prop where
  | done {s : State} : s.opened = [] → Lexed s [] [] none
  | fault {s : State} {cs : Text} {f : Fault} : Faulty s cs f → Lexed s cs [] (some f)
  | piece {s s' : State} {p : Piece} {r : Text} {ps : List Piece} {f : Option Fault} :
      Reads s p r s' → Lexed s' r ps f → Lexed s (p.text ++ r) (p :: ps) f

theorem lexed (cs : Text) : Lexed {} cs (lex cs).1 (lex cs).2 := by
  have ok : ∀ {s : State} {cs : Text} {ps : List Piece}, Lexes s cs ps → Lexed s cs ps none := by
    intro s cs ps h
    induction h with
    | done h => exact .done h
    | piece h _ ih => exact .piece h ih
  have bad : ∀ {s : State} {cs : Text} {ps : List Piece} {f : Fault}, Fails s cs ps f →
      Lexed s cs ps (some f) := by
    intro s cs ps f h
    induction h with
    | here h => exact .fault h
    | later h _ ih => exact .piece h ih
  cases h : (lex cs).2 with
  | none => exact ok (lexes_iff.1 (Prod.ext rfl h))
  | some f => exact bad (fails_iff.1 (Prod.ext rfl h))

/-- The rules read one piece at each point, so what comes first is what they let the lexer read. -/
theorem Lexed.next {s s' : State} {p : Piece} {r : Text} {ps : List Piece} {f : Option Fault}
    (h : Lexed s (p.text ++ r) ps f) (hr : Reads s p r s') :
    ∃ ps', ps = p :: ps' ∧ Lexed s' r ps' f := by
  generalize hx : p.text ++ r = x at h
  obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil hr.text_ne_nil
  cases h with
  | done _ => rw [hv] at hx; cases hx
  | fault hf =>
    have hc : c :: (v ++ r) = x := by rw [← hx, hv]; rfl
    rw [← hc] at hf
    have h₁ := next_complete (c := c) (cs := v ++ r) (by rw [hv]; rfl) hr
    rw [next_eq_error.2 hf] at h₁
    cases h₁
  | piece hr' h' =>
    obtain ⟨rfl, rfl, rfl⟩ := hr.unique hr' hx
    exact ⟨_, rfl, h'⟩

theorem Lexed.nil {s : State} {ps : List Piece} {f : Option Fault} (h : Lexed s [] ps f)
    (ho : s.opened = []) : ps = [] ∧ f = none := by
  generalize hx : ([] : Text) = x at h
  cases h with
  | done _ => exact ⟨rfl, rfl⟩
  | fault hf => rw [← hx] at hf; exact absurd ho (faulty_nil.1 hf).1
  | piece hr _ => exact absurd (List.append_eq_nil_iff.1 hx.symm).1 hr.text_ne_nil

/-! ## Where the lexer is -/

theorem Reads.offset {s s' : State} {p : Piece} {r : Text} (h : Reads s p r s') :
    s'.offset = s.offset + p.text.length := by
  cases h <;> simp [State.past, State.punct, Piece.text]

/-- The interpolations open after a piece have the quotes of those before it, or begin with it. -/
theorem Reads.quotes {s s' : State} {p : Piece} {r : Text} (h : Reads s p r s') :
    ∀ i ∈ s'.opened, (∃ j ∈ s.opened, j.quote = i.quote) ∨ i.quote = s.offset := by
  have same : ∀ i ∈ s.opened, (∃ j ∈ s.opened, j.quote = i.quote) ∨ i.quote = s.offset :=
    fun i hi => .inl ⟨i, hi, rfl⟩
  cases h with
  | punct _ _ _ =>
    intro i hi
    simp only [State.punct] at hi
    split at hi
    · cases hi
    · rename_i j js ho
      have of : ∀ k : Interpolation, k.quote = j.quote → i ∈ k :: js →
          (∃ j ∈ s.opened, j.quote = i.quote) ∨ i.quote = s.offset := by
        intro k hk hi
        rw [ho]
        rcases List.mem_cons.1 hi with rfl | hi
        · exact .inl ⟨j, List.mem_cons_self, hk.symm⟩
        · exact .inl ⟨i, List.mem_cons_of_mem _ hi, rfl⟩
      split at hi
      · exact of _ (by rfl) hi
      · split at hi <;> exact of _ (by rfl) hi
  | head _ _ =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact .inr rfl
    · exact same i hi
  | @mid i₀ is _ _ _ ho _ _ _ =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact .inl ⟨i₀, by rw [ho]; exact List.mem_cons_self, rfl⟩
    · exact .inl ⟨i, by rw [ho]; exact List.mem_cons_of_mem _ hi, rfl⟩
  | tail ho _ _ =>
    intro i hi
    exact .inl ⟨i, by rw [ho]; exact List.mem_cons_of_mem _ hi, rfl⟩
  | _ => exact same

/-- The lexer is after the character `b`, where every interpolation open began. -/
def Within (b : Nat) (s : State) : Prop :=
  b ≤ s.offset ∧ ∀ i ∈ s.opened, b ≤ i.quote ∧ i.quote ≤ s.offset

theorem Within.closed {s : State} (h : s.opened = []) : Within s.offset s :=
  ⟨Nat.le_refl _, by simp [h]⟩

theorem Within.next {b : Nat} {s s' : State} {p : Piece} {r : Text} (h : Within b s)
    (hr : Reads s p r s') : Within b s' := by
  have ho := hr.offset
  refine ⟨by have := h.1; omega, fun i hi => ?_⟩
  rcases hr.quotes i hi with ⟨j, hj, e⟩ | e
  · have := h.2 j hj; omega
  · have := h.1; omega

theorem Within.firstQuote {b : Nat} {s : State} (h : Within b s) :
    b ≤ s.firstQuote s.offset ∧ s.firstQuote s.offset ≤ s.offset := by
  unfold State.firstQuote
  split
  · exact ⟨h.1, Nat.le_refl _⟩
  · rename_i i hi
    exact h.2 i (List.mem_of_getLast? hi)

/-- A lexical error is on the line that the lexer is on, and after `b`. -/
theorem Faulty.place {b : Nat} {s : State} {cs : Text} {f : Fault} (h : Faulty s cs f)
    (hb : Within b s) : ∃ u v, cs = u ++ v ∧ '\n' ∉ u ∧ b ≤ f.offset
      ∧ f.offset ≤ s.offset + u.length := by
  have hq := hb.firstQuote
  have h0 := hb.1
  cases h with
  | unexpected _ _ _ _ => exact ⟨[], _, rfl, by simp, h0, Nat.le_refl _⟩
  | noLetter _ _ _ _ => exact ⟨[], _, rfl, by simp, h0, Nat.le_refl _⟩
  | number _ _ hi =>
    unfold BreaksAt at hi
    split at hi
    · subst hi
      exact ⟨[], _, rfl, by simp, h0, Nat.le_refl _⟩
    · obtain ⟨w, r, rfl, rfl, hw, _⟩ := hi
      refine ⟨w, r, rfl, ?_, Nat.le_trans h0 (Nat.le_add_right _ _), Nat.le_refl _⟩
      rcases hw with ⟨_, hw⟩ | ⟨p, d, hp, rfl⟩
      · exact hw.no_newline
      · exact isWordChar_newline (by simpa using ⟨by decide, isWordChar_base hp⟩)
  | leadingZero _ _ => exact ⟨[], _, rfl, by simp, h0, Nat.le_refl _⟩
  | @index w r _ _ hw _ _ =>
    exact ⟨w, r, rfl, hw.no_newline, Nat.le_trans h0 (Nat.le_add_right _ _), Nat.le_refl _⟩
  | @escape c w t r hc hw _ =>
    refine ⟨c :: w, r, rfl, ?_, by show b ≤ s.offset + w.length + 1; omega, by
      show s.offset + w.length + 1 ≤ s.offset + (w.length + 1); omega⟩
    have : c ≠ '\n' := by
      rcases hc with rfl | ⟨_, rfl⟩ <;> decide
    simpa using ⟨this.symm, hw.no_newline⟩
  | openText _ _ _ => exact ⟨[], _, rfl, by simp, hq.1, hq.2⟩
  | openCode _ _ => exact ⟨[], _, rfl, by simp, hq.1, hq.2⟩
  | openSpec _ _ _ => exact ⟨[], _, rfl, by simp, hq.1, hq.2⟩
  | spec _ _ _ _ => exact ⟨[], _, rfl, by simp, h0, Nat.le_refl _⟩

theorem Lexed.fault_after {b : Nat} {s : State} {cs : Text} {ps : List Piece} {f : Fault}
    (h : Lexed s cs ps (some f)) (hb : Within b s) : b ≤ f.offset := by
  generalize hg : some f = g at h
  induction h with
  | done _ => cases hg
  | fault hf =>
    cases hg
    obtain ⟨_, _, _, _, h, _⟩ := hf.place hb
    exact h
  | piece hr _ ih => exact ih (hb.next hr) hg

/-! ## The start of a line -/

theorem Reads.newline_only {s s' : State} {p : Piece} {r : Text} (h : Reads s p r s')
    (hn : '\n' ∈ p.text) : p = .newline ∧ s'.opened = [] := by
  cases p with
  | newline => cases h with | newline ho => exact ⟨rfl, ho⟩
  | token t w => exact absurd hn h.no_newline
  | blank c =>
    cases h with
    | blank hc => rcases hc with rfl | rfl <;> simp [Piece.text] at hn
  | comment w =>
    cases h with
    | comment hw _ =>
      simp only [Piece.text, List.mem_cons] at hn
      rcases hn with hn | hn | hn
      · exact absurd hn (by decide)
      · exact absurd hn (by decide)
      · exact absurd rfl (hw _ hn)

/-- A text without a newline that begins one is in its first line. -/
theorem line_split {w r u v : Text} (h : w ++ r = u ++ '\n' :: v) (hw : '\n' ∉ w) :
    ∃ x, u = w ++ x ∧ r = x ++ '\n' :: v := by
  rcases List.append_eq_append_iff.1 h with ⟨x, hu, hr⟩ | ⟨x, rfl, hr⟩
  · exact ⟨x, hu, hr⟩
  · cases x with
    | nil => exact ⟨[], by simp, by simpa using hr.symm⟩
    | cons c x =>
      simp only [List.cons_append, List.cons.injEq] at hr
      exact absurd (by simp [← hr.1]) hw

/-- **The lexer starts each line afresh**: when a newline comes after `u`, it stops at an error
before it, or it reads what comes after the newline in no interpolation. -/
theorem Lexed.line {b : Nat} {s : State} {cs : Text} {ps : List Piece} {f : Option Fault}
    (h : Lexed s cs ps f) : Within b s → ∀ u v, cs = u ++ '\n' :: v →
      (∃ g w, f = some g ∧ g.offset ≤ s.offset + u.length ∧ u = ps.flatMap Piece.text ++ w)
        ∨ ∃ s' x y, s'.opened = [] ∧ s'.offset = s.offset + u.length + 1
            ∧ ps = x ++ .newline :: y ∧ x.flatMap Piece.text = u ∧ Lexed s' v y f := by
  induction h with
  | done _ => intro _ u v hx; simp at hx
  | fault hf =>
    intro hb u v hx
    obtain ⟨w, r, rfl, hn, _, hle⟩ := hf.place hb
    obtain ⟨x, rfl, _⟩ := line_split hx hn
    exact .inl ⟨_, w ++ x, rfl, by rw [List.length_append]; omega, rfl⟩
  | @piece s s' p r ps f hr h' ih =>
    intro hb u v hx
    have ho := hr.offset
    have hsplit : (p = .newline ∧ u = [] ∧ r = v ∧ s'.opened = [])
        ∨ ∃ x, u = p.text ++ x ∧ r = x ++ '\n' :: v := by
      by_cases hn : '\n' ∈ p.text
      · obtain ⟨rfl, hc⟩ := hr.newline_only hn
        cases u with
        | nil =>
          simp only [Piece.text, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hx
          exact .inl ⟨rfl, rfl, hx, hc⟩
        | cons c u =>
          simp only [Piece.text, List.cons_append, List.nil_append, List.cons.injEq] at hx
          exact .inr ⟨u, by simp [Piece.text, ← hx.1], hx.2⟩
      · exact .inr (line_split hx hn)
    rcases hsplit with ⟨rfl, rfl, rfl, hc⟩ | ⟨x, rfl, hy⟩
    · exact .inr ⟨s', [], ps, hc, by rw [ho]; rfl, rfl, rfl, h'⟩
    · rw [List.length_append]
      rcases ih (hb.next hr) x v hy with ⟨g, w, hg, hle, rfl⟩ | ⟨s₂, a, y, h₁, h₂, rfl, rfl, h₅⟩
      · exact .inl ⟨g, w, hg, by omega, by simp⟩
      · exact .inr ⟨s₂, p :: a, y, h₁, by omega, rfl, rfl, h₅⟩

/-! ## What a line holds -/

/-- A run of blanks and a `///` comment. -/
def isDocLine (line : Text) : Bool :=
  (text% "///").isPrefixOf (line.dropWhile fun c => c == ' ' || c == '\t')

theorem isDocLine_blank {c : Char} (line : Text) (hc : c = ' ' ∨ c = '\t') :
    isDocLine (c :: line) = isDocLine line := by
  rcases hc with rfl | rfl <;> simp [isDocLine]

/-- **A line that holds a doc comment alone has no token and no lexical error** (lexical.doc-comments):
the tokens after it are on later lines, and so is the error. -/
theorem Lexed.docLine {cs : Text} : ∀ {s : State} {ps : List Piece} {f : Option Fault},
    Lexed s cs ps f → s.opened = [] → isDocLine (cs.takeWhile (· != '\n')) → ∀ o l,
      (∀ t ∈ place o l ps, l < t.line)
        ∧ ∀ g, f = some g → ∃ u v, cs = u ++ '\n' :: v ∧ s.offset + u.length < g.offset := by
  induction cs with
  | nil => intro _ _ _ _ _ hd; exact absurd hd (by decide)
  | cons c cs ih =>
    intro s ps f h ho hd o l
    by_cases hc : c = ' ' ∨ c = '\t'
    · have hn : (c != '\n') = true := by rcases hc with rfl | rfl <;> decide
      rw [List.takeWhile_cons, hn] at hd
      simp only [ite_true] at hd
      rw [isDocLine_blank _ hc] at hd
      obtain ⟨ps', rfl, h'⟩ := Lexed.next (p := .blank c) (r := cs) h (.blank hc)
      obtain ⟨h₁, h₂⟩ := ih h' ho hd (o + 1) l
      refine ⟨by simpa only [Stilt.Lexical.place] using h₁, fun g hg => ?_⟩
      obtain ⟨u, v, rfl, hu⟩ := h₂ g hg
      refine ⟨c :: u, v, rfl, ?_⟩
      have : (s.past 1).offset = s.offset + 1 := rfl
      simp only [List.length_cons]
      omega
    · -- The comment.
      have hcs : (c :: cs).takeWhile (· != '\n') ++ (c :: cs).dropWhile (· != '\n') = c :: cs :=
        List.takeWhile_append_dropWhile
      have hends := endsLine_dropWhile (c :: cs)
      have hline : ∀ d ∈ (c :: cs).takeWhile (· != '\n'), d ≠ '\n' := fun d hd => by
        simpa using mem_takeWhile hd
      generalize (c :: cs).takeWhile (· != '\n') = line at *
      generalize (c :: cs).dropWhile (· != '\n') = r at *
      have hself : line.dropWhile (fun c => c == ' ' || c == '\t') = line := by
        cases line with
        | nil => rfl
        | cons d line =>
          simp only [List.cons_append, List.cons.injEq] at hcs
          rw [hcs.1, List.dropWhile_cons]
          simp [not_or.1 hc]
      unfold isDocLine at hd
      rw [hself, List.isPrefixOf_iff_prefix] at hd
      obtain ⟨w, rfl⟩ := hd
      have hx : c :: cs = (Piece.comment ('/' :: w)).text ++ r := hcs.symm
      rw [hx] at h ⊢
      have hw : ∀ d ∈ '/' :: w, d ≠ '\n' := fun d hd => hline d (by
        simp only [List.mem_cons, List.mem_append] at hd ⊢
        rcases hd with rfl | hd
        · simp
        · exact .inr hd)
      obtain ⟨ps', rfl, h'⟩ := h.next (.comment hw hends)
      rcases hends with rfl | ⟨v, rfl⟩
      · -- The text ends there.
        obtain ⟨rfl, rfl⟩ := h'.nil ho
        exact ⟨by simp [Stilt.Lexical.place], nofun⟩
      · obtain ⟨ps'', rfl, h''⟩ := Lexed.next (p := .newline) (r := v) h' (.newline ho)
        refine ⟨fun t ht => ?_, fun g hg => ?_⟩
        · simp only [Stilt.Lexical.place] at ht
          exact ((place_ordered _ _ _).1 t ht).2
        · subst hg
          refine ⟨(Piece.comment ('/' :: w)).text, v, rfl, ?_⟩
          have := h''.fault_after (.closed ho)
          simp only [State.past, Piece.text, List.length_cons] at this ⊢
          omega

/-- Whether a line starts, in its first column, with a whole word. -/
def startsWord (line w : Text) : Bool :=
  w.isPrefixOf line && !startsWith isWordChar (line.drop w.length)

/-- **A line that begins with a word has its token**, before any lexical error. -/
theorem Lexed.wordLine {s : State} {cs : Text} {ps : List Piece} {f : Option Fault}
    (h : Lexed s cs ps f) (ho : s.opened = []) {w : Text} {t : Tok}
    (hs : startsWord (cs.takeWhile (· != '\n')) w) (hw : IsWord w) (ht : wordTok w = some t)
    (o l : Nat) : ⟨t, o, w.length, l⟩ ∈ place o l ps ∧ ∀ g, f = some g → s.offset < g.offset := by
  have hcs : cs.takeWhile (· != '\n') ++ cs.dropWhile (· != '\n') = cs :=
    List.takeWhile_append_dropWhile
  have hends := endsLine_dropWhile cs
  generalize cs.takeWhile (· != '\n') = line at *
  generalize cs.dropWhile (· != '\n') = r at *
  simp only [startsWord, Bool.and_eq_true, List.isPrefixOf_iff_prefix, Bool.not_eq_true'] at hs
  obtain ⟨⟨x, rfl⟩, hx⟩ := hs
  rw [List.drop_left] at hx
  have hx : startsWith isWordChar (x ++ r) = false := by
    cases x with
    | cons _ _ => exact hx
    | nil =>
      rcases hends with rfl | ⟨v, rfl⟩
      · rfl
      · show isWordChar '\n' = false
        decide
  have hr : Reads s (.token t w) (x ++ r) (s.past w.length) := .word hw hx ht
  subst hcs
  rw [List.append_assoc] at h
  obtain ⟨ps', rfl, h'⟩ := Lexed.next (p := .token t w) h hr
  refine ⟨by simp [place], ?_⟩
  rintro g rfl
  have := h'.fault_after (.closed (s := s.past w.length) ho)
  have h0 := List.length_pos_iff.2 hr.text_ne_nil
  simp only [State.past, Piece.text] at this h0
  omega

/-! ## Lines and offsets -/

/-- Only a newline's piece holds one. -/
def ByLines (ps : List Piece) : Prop := ∀ p ∈ ps, p = .newline ∨ '\n' ∉ p.text

theorem Lexed.byLines {s : State} {cs : Text} {ps : List Piece} {f : Option Fault}
    (h : Lexed s cs ps f) : ByLines ps := by
  induction h with
  | done _ => simp [ByLines]
  | fault _ => simp [ByLines]
  | piece hr _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Classical.byCases (fun hn => .inl (hr.newline_only hn).1) .inr
    · exact ih q hq

theorem place_append {xs ys : List Piece} : ∀ {o l : Nat}, ByLines xs → place o l (xs ++ ys) =
    place o l xs ++ place (o + (xs.flatMap Piece.text).length)
      (l + (xs.flatMap Piece.text).count '\n') ys := by
  induction xs with
  | nil => intro o l _; rfl
  | cons p xs ih =>
    intro o l h
    have later : ∀ o' l', o' = o + p.text.length → l' = l + p.text.count '\n' →
        place o' l' (xs ++ ys) = place o' l' xs
          ++ place (o + ((p :: xs).flatMap Piece.text).length)
            (l + ((p :: xs).flatMap Piece.text).count '\n') ys := by
      rintro _ _ rfl rfl
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      simp only [List.flatMap_cons, List.length_append, List.count_append, Nat.add_assoc]
    have hc : p ≠ .newline → p.text.count '\n' = 0 := fun hne =>
      List.count_eq_zero.2 ((h p List.mem_cons_self).resolve_left hne)
    cases p with
    | newline => exact later _ _ rfl rfl
    | token t w => exact congrArg (_ :: ·) (later _ _ rfl (by rw [hc (by simp)]; rfl))
    | blank c => exact later _ _ rfl (by rw [hc (by simp)]; rfl)
    | comment w => exact later _ _ rfl (by rw [hc (by simp)]; rfl)

/-- A token is where so many characters and newlines come before it. -/
theorem place_after {ps : List Piece} (h : ByLines ps) (o l : Nat) {t : Placed}
    (ht : t ∈ place o l ps) : ∃ u v, ps.flatMap Piece.text = u ++ v ∧ ps ≠ []
      ∧ t.offset = o + u.length ∧ t.line = l + u.count '\n' := by
  induction ps generalizing o l with
  | nil => simp [place] at ht
  | cons p ps ih =>
    have ih := fun {o l} => ih (o := o) (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have later : ∀ o' l', t ∈ place o' l' ps → o' = o + p.text.length →
        l' = l + p.text.count '\n' → ∃ u v, (p :: ps).flatMap Piece.text = u ++ v ∧ p :: ps ≠ []
          ∧ t.offset = o + u.length ∧ t.line = l + u.count '\n' := by
      rintro o' l' ht rfl rfl
      obtain ⟨u, v, e, _, h₁, h₂⟩ := ih ht
      exact ⟨p.text ++ u, v, by simp [e], by simp, by rw [h₁, List.length_append]; omega,
        by rw [h₂, List.count_append]; omega⟩
    have hc : p ≠ .newline → p.text.count '\n' = 0 := fun hne =>
      List.count_eq_zero.2 ((h p List.mem_cons_self).resolve_left hne)
    cases p with
    | newline => exact later (o + 1) (l + 1) ht rfl rfl
    | token t' w =>
      simp only [place, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], _, rfl, by simp, rfl, rfl⟩
      · exact later _ _ ht rfl (by rw [hc (by simp)]; rfl)
    | blank c => exact later (o + 1) l ht rfl (by rw [hc (by simp)]; rfl)
    | comment w =>
      exact later (o + (w.length + 2)) l ht rfl (by rw [hc (by simp)]; rfl)

end Stilt.Lexical
