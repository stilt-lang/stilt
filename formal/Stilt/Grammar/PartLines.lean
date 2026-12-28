import Stilt.Grammar.FirstError
import Stilt.Grammar.Parts

/-!
# The lines of a text, and what the lexer finds on each

Reading a text in parts looks at its lines, and the lexer at its characters. `lines_of` says
where the lexer is when a line starts. So a line that holds a doc comment alone holds nothing else
(`quiet_line`), one that begins a declaration has that word's token (`word_line`), and the doc
comments are among the tokens in the order of the text (`merge_spec`).
-/

namespace Stilt.Grammar

open Stilt.Lexical Stilt.Recovery

/-! ## The lines of a text -/

theorem dropLine_split (cs : Text) : dropLines 1 cs = []
    ∨ ∃ u, cs = u ++ '\n' :: dropLines 1 cs ∧ u.count '\n' = 0 := by
  have h : cs.takeWhile (· != '\n') ++ cs.dropWhile (· != '\n') = cs :=
    List.takeWhile_append_dropWhile
  have hn : (cs.takeWhile (· != '\n')).count '\n' = 0 := List.count_eq_zero.2 fun hm => by
    simpa using mem_takeWhile hm
  rcases endsLine_dropWhile cs with e | ⟨v, e⟩
  · exact .inl (by simp [dropLines, e])
  · have hv : dropLines 1 cs = v := by simp [dropLines, e]
    rw [e] at h
    exact .inr ⟨_, by rw [hv]; exact h.symm, hn⟩

/-- After `i + 1` newlines there is nothing, or `i` newlines and one more come before. -/
theorem dropLines_split : ∀ (i : Nat) (cs : Text), dropLines (i + 1) cs = []
    ∨ ∃ u, cs = u ++ '\n' :: dropLines (i + 1) cs ∧ u.count '\n' = i := by
  intro i
  induction i with
  | zero => exact dropLine_split
  | succ i ih =>
    intro cs
    have step : dropLines (i + 1 + 1) cs = dropLines (i + 1) (dropLines 1 cs) := rfl
    rw [step]
    rcases ih (dropLines 1 cs) with h | ⟨u, h, hu⟩
    · exact .inl h
    · rcases dropLine_split cs with e | ⟨t, e, ht⟩
      · rw [e] at h; simp at h
      · refine .inr ⟨t ++ '\n' :: u, ?_, by simp [ht, hu]⟩
        exact e.trans ((congrArg (t ++ '\n' :: ·) h).trans (by simp))

theorem dropLines_add (a b : Nat) : ∀ cs, dropLines (a + b) cs = dropLines b (dropLines a cs) := by
  induction a with
  | zero => intro cs; rw [Nat.zero_add]; rfl
  | succ a ih => intro cs; rw [Nat.add_right_comm a 1 b]; exact ih _

theorem count_take {u v : Text} {k : Nat} (h : u.length ≤ k) :
    u.count '\n' ≤ ((u ++ v).take k).count '\n' :=
  (List.prefix_take_iff.2 ⟨List.prefix_append _ _, h⟩).sublist.count_le _

/-- Where the lexer that starts on the line `n` is when the line `m` starts: it stopped before, or
it reads the line outside every interpolation. -/
theorem lines_of {cs : Text} {n m : Nat} (hn : 1 ≤ n) (hm : n ≤ m) (hl : lineText cs m ≠ [])
    (o : Nat) :
    (∃ g, (lex (fromLine cs n)).2 = some g
        ∧ n + ((fromLine cs n).take g.offset).count '\n' < m
        ∧ ∀ t ∈ place o n (lex (fromLine cs n)).1, t.line < m)
      ∨ ∃ s b u, s.opened = [] ∧ Lexed s (fromLine cs m) b (lex (fromLine cs n)).2
        ∧ fromLine cs n = u ++ fromLine cs m ∧ u.length = s.offset ∧ n + u.count '\n' = m
        ∧ (∀ t ∈ place (o + s.offset) m b, t ∈ place o n (lex (fromLine cs n)).1)
        ∧ ∀ t ∈ place o n (lex (fromLine cs n)).1, m ≤ t.line → t ∈ place (o + s.offset) m b := by
  have hv : fromLine cs m ≠ [] := by
    intro h
    rw [lineText, h] at hl
    exact hl rfl
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hadd : fromLine cs (n + i) = dropLines i (fromLine cs n) := by
    have : n + i - 1 = (n - 1) + i := by omega
    rw [fromLine, this, dropLines_add]; rfl
  rw [hadd] at hv ⊢
  generalize fromLine cs n = w at hv ⊢
  have hw := lexed w
  have hb := hw.byLines
  generalize (lex w).1 = ps at hw hb ⊢
  generalize (lex w).2 = f at hw ⊢
  cases i with
  | zero => exact .inr ⟨{}, ps, [], rfl, hw, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h⟩
  | succ i =>
    rcases dropLines_split i w with h | ⟨u, hu, hc⟩
    · exact absurd h hv
    generalize dropLines (i + 1) w = v at hv hu ⊢
    rcases hw.line (.closed rfl) u v hu with ⟨g, x, hg, hle, hx⟩ | ⟨s, a, b, h₁, h₂, rfl, h₄, h₅⟩
    · refine .inl ⟨g, hg, ?_, fun t ht => ?_⟩
      · have h0 : g.offset ≤ u.length :=
          Nat.le_trans hle (by show 0 + u.length ≤ u.length; omega)
        rw [hu, List.take_append_of_le_length h0]
        have := (List.take_sublist g.offset u).count_le '\n'
        omega
      · obtain ⟨y, z, he, _, _, hl⟩ := place_after hb o n ht
        have : y.count '\n' ≤ u.count '\n' := by
          rw [hx, he, List.count_append, List.count_append]; omega
        omega
    · have hba : ByLines a := fun p hp => hb p (List.mem_append_left _ hp)
      have hs : s.offset = u.length + 1 := h₂.trans (by show 0 + u.length + 1 = _; omega)
      have hp : place o n (a ++ .newline :: b)
          = place o n a ++ place (o + s.offset) (n + (i + 1)) b := by
        rw [place_append hba, h₄, hc, hs]; rfl
      refine .inr ⟨s, b, u ++ ['\n'], h₁, h₅, by simpa using hu, by simp [hs], by simp [hc],
        fun t ht => ?_, fun t ht hle => ?_⟩
      · rw [hp]; exact List.mem_append_right _ ht
      · rw [hp] at ht
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨y, z, he, _, _, hl⟩ := place_after hba o n ht
          rw [h₄] at he
          have : y.count '\n' ≤ u.count '\n' := by rw [he, List.count_append]; omega
          omega
        · exact ht

/-- **A line that holds a doc comment alone holds nothing else**: no token is on it, and no lexical
error. -/
theorem quiet_line {cs : Text} {n m : Nat} (hn : 1 ≤ n) (hm : n ≤ m)
    (hd : isDocLine (lineText cs m)) (o : Nat) :
    (∀ t ∈ place o n (lex (fromLine cs n)).1, t.line ≠ m)
      ∧ ∀ g, (lex (fromLine cs n)).2 = some g →
          n + ((fromLine cs n).take g.offset).count '\n' ≠ m := by
  have hl : lineText cs m ≠ [] := by
    intro h
    rw [h] at hd
    exact absurd hd (by decide)
  rcases lines_of hn hm hl o with ⟨g, hg, h₁, h₂⟩ | ⟨s, b, u, ho, hb, hu, hlen, hc, _, hin⟩
  · refine ⟨fun t ht => by have := h₂ t ht; omega, fun g' hg' => ?_⟩
    rw [hg] at hg'
    cases hg'
    omega
  · obtain ⟨ht, hf⟩ := hb.docLine ho hd (o + s.offset) m
    refine ⟨fun t ht' e => ?_, fun g hg => ?_⟩
    · have := ht t (hin t ht' (by omega)); omega
    · obtain ⟨x, v, hx, hlt⟩ := hf g hg
      have e : fromLine cs n = (u ++ x ++ ['\n']) ++ v := by rw [hu, hx]; simp
      have := count_take (u := u ++ x ++ ['\n']) (v := v) (k := g.offset) (by simp; omega)
      rw [← e] at this
      simp only [List.count_append, List.count_singleton_self] at this
      omega

/-! ## A line that begins a declaration -/

theorem partWords_spec : ∀ k ∈ partWords, IsWord k.text ∧ wordTok k.text = some (.keyword k) := by
  intro k hk
  simp only [partWords, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨_, _, rfl, by decide, by decide⟩, by decide⟩

theorem beginsPart_spec {line : Text} (h : beginsPart line) :
    ∃ w t, startsWord line w ∧ IsWord w ∧ wordTok w = some t ∧ t ≠ .sep := by
  unfold beginsPart at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨k, hk, hs⟩ := List.any_eq_true.1 h
    obtain ⟨h₁, h₂⟩ := partWords_spec k hk
    exact ⟨_, _, hs, h₁, h₂, by intro h; cases h⟩
  · rw [Bool.and_eq_true] at h
    exact ⟨_, .lower Contextual.meta.text, h.1, ⟨_, _, rfl, by decide, by decide⟩, by decide,
      by intro h; cases h⟩

/-- A line that begins a declaration has a token, unless a lexical error is on a line before. -/
theorem word_line {cs : Text} {n m : Nat} (hn : 1 ≤ n) (hm : n ≤ m)
    (hb : beginsPart (lineText cs m)) (o : Nat) :
    (∃ g, (lex (fromLine cs n)).2 = some g
        ∧ n + ((fromLine cs n).take g.offset).count '\n' < m)
      ∨ ∃ t ∈ place o n (lex (fromLine cs n)).1, t.line = m ∧ t.tok ≠ .sep
          ∧ ∀ g, (lex (fromLine cs n)).2 = some g → t.offset < o + g.offset := by
  obtain ⟨w, t, hs, hw, ht, hne⟩ := beginsPart_spec hb
  have hl : lineText cs m ≠ [] := by
    intro h
    rw [h] at hb
    exact absurd hb (by decide)
  rcases lines_of hn hm hl o with ⟨g, hg, h₁, _⟩ | ⟨s, b, u, ho, hb', _, _, _, hin, _⟩
  · exact .inl ⟨g, hg, h₁⟩
  · obtain ⟨h₁, h₂⟩ := hb'.wordLine ho hs hw ht (o + s.offset) m
    exact .inr ⟨_, hin _ h₁, rfl, hne, fun g hg => by
      have := h₂ g hg
      show o + s.offset < o + g.offset
      omega⟩

/-! ## Doc comments -/

theorem docs_after {ps : List Piece} (h : ByLines ps) (o l : Nat) {d : DocComment}
    (hd : d ∈ docComments o l ps) : ∃ u v, ps.flatMap Piece.text = u ++ v ∧ ps ≠ []
      ∧ d.offset = o + u.length ∧ d.line = l + u.count '\n' := by
  induction ps generalizing o l with
  | nil => simp [docComments] at hd
  | cons p ps ih =>
    have later : ∀ o' l', d ∈ docComments o' l' ps → o' = o + p.text.length →
        l' = l + p.text.count '\n' → ∃ u v, (p :: ps).flatMap Piece.text = u ++ v ∧ p :: ps ≠ []
          ∧ d.offset = o + u.length ∧ d.line = l + u.count '\n' := by
      rintro o' l' hd rfl rfl
      obtain ⟨u, v, e, _, h₁, h₂⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _ _ hd
      exact ⟨p.text ++ u, v, by simp [e], by simp, by rw [h₁, List.length_append]; omega,
        by rw [h₂, List.count_append]; omega⟩
    have hc : p ≠ .newline → p.text.count '\n' = 0 := fun hne =>
      List.count_eq_zero.2 ((h p List.mem_cons_self).resolve_left hne)
    cases p with
    | newline => exact later (o + 1) (l + 1) hd rfl rfl
    | token t w => exact later (o + w.length) l hd rfl (by rw [hc (by simp)]; rfl)
    | blank c => exact later (o + 1) l hd rfl (by rw [hc (by simp)]; rfl)
    | comment w =>
      simp only [docComments] at hd
      split at hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨[], _, rfl, by simp, rfl, rfl⟩
        · exact later _ _ hd rfl (by rw [hc (by simp)]; rfl)
      · exact later _ _ hd rfl (by rw [hc (by simp)]; rfl)

theorem docs_ordered (ps : List Piece) : ∀ o l, (∀ d ∈ docComments o l ps, o ≤ d.offset)
    ∧ (docComments o l ps).Pairwise (·.offset ≤ ·.offset) := by
  induction ps with
  | nil => intro _ _; exact ⟨by simp [docComments], by simp [docComments]⟩
  | cons p ps ih =>
    intro o l
    have later : ∀ o' l', o ≤ o' → (∀ d ∈ docComments o' l' ps, o ≤ d.offset)
        ∧ (docComments o' l' ps).Pairwise (·.offset ≤ ·.offset) :=
      fun o' l' h => ⟨fun d hd => Nat.le_trans h ((ih o' l').1 d hd), (ih o' l').2⟩
    cases p with
    | token t w => exact later _ _ (Nat.le_add_right _ _)
    | newline => exact later _ _ (Nat.le_add_right _ _)
    | blank c => exact later _ _ (Nat.le_add_right _ _)
    | comment w =>
      have h := later (o + (w.length + 2)) l (Nat.le_add_right _ _)
      simp only [docComments]
      split
      · refine ⟨fun d hd => ?_, List.pairwise_cons.2 ⟨fun d hd => h.1 d hd, h.2⟩⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Nat.le_refl _
        · exact h.1 d hd
      · exact h

/-- A comment on an earlier line than a token comes before it. -/
theorem before_line {t u v u' v' : Text} (h : t = u ++ v) (h' : t = u' ++ v')
    (hc : u.count '\n' < u'.count '\n') : u.length < u'.length := by
  refine Nat.lt_of_not_le fun hle => ?_
  have := (List.prefix_of_prefix_length_le (l₃ := t) ⟨v', h'.symm⟩ ⟨v, h.symm⟩ hle).sublist.count_le
    (a := '\n')
  omega

/-- The comments of the runs are in the order of the text. -/
theorem runs_sorted {ts : List Placed} {ds : List DocComment}
    (h : ds.Pairwise (·.offset ≤ ·.offset)) : (runs ts ds).Pairwise fun r r' =>
      (docToken ts r none).offset ≤ (docToken ts r' none).offset := by
  rw [← runs_flatten ts ds, List.pairwise_flatten] at h
  refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hall => ?_) h.2
  obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil fun e => runs_ne_nil ts ds (e ▸ hr)
  obtain ⟨d', r', rfl⟩ := List.exists_cons_of_ne_nil fun e => runs_ne_nil ts ds (e ▸ hr')
  exact hall d List.mem_cons_self d' List.mem_cons_self

/-- `merge` puts the runs `rs` among the tokens `vs`, which it keeps, and each run is after every
token that begins before it. The end of the file stays last. -/
theorem merge_spec (ts : List Placed) {e : Seen} (he : e.class_ = .endOfFile) :
    ∀ (fuel : Nat) (rs : List (List DocComment)) (vs : List Seen),
      rs.length + vs.length + 1 ≤ fuel → [] ∉ rs →
      (rs.Pairwise fun r r' => (docToken ts r none).offset ≤ (docToken ts r' none).offset) →
      (∀ v ∈ vs, isDoc v = false) →
      ∃ ms, merge ts fuel rs (vs ++ [e]) = ms ++ [e]
        ∧ (∀ v ∈ ms, v ∈ vs ∨ ∃ r ∈ rs, ∃ c, v = docToken ts r c)
        ∧ (∀ v ∈ vs, v ∈ ms)
        ∧ ∀ a d b, ms = a ++ d :: b → isDoc d → ∀ v ∈ a, isDoc v = false →
            v.offset ≤ d.offset := by
  intro fuel
  induction fuel with
  | zero => intro rs vs h; omega
  | succ fuel ih =>
    intro rs vs hf hne hs hv
    cases rs with
    | nil =>
      refine ⟨vs, rfl, fun v h => .inl h, fun v h => h, ?_⟩
      rintro a d b rfl hd
      rw [hv d (by simp)] at hd
      cases hd
    | cons r rs =>
      have hs' := List.pairwise_cons.1 hs
      simp only [List.length_cons] at hf
      have first : ∀ c, merge ts (fuel + 1) (r :: rs) (vs ++ [e])
          = docToken ts r c :: merge ts fuel rs (vs ++ [e]) →
          ∃ ms, merge ts (fuel + 1) (r :: rs) (vs ++ [e]) = ms ++ [e]
            ∧ (∀ v ∈ ms, v ∈ vs ∨ ∃ r' ∈ r :: rs, ∃ c, v = docToken ts r' c)
            ∧ (∀ v ∈ vs, v ∈ ms)
            ∧ ∀ a d b, ms = a ++ d :: b → isDoc d → ∀ v ∈ a, isDoc v = false →
                v.offset ≤ d.offset := by
        intro c hm
        obtain ⟨ms, h₁, h₂, h₃, h₄⟩ := ih rs vs (by omega)
          (fun h => hne (List.mem_cons_of_mem _ h)) hs'.2 hv
        refine ⟨docToken ts r c :: ms, by rw [hm, h₁]; rfl, fun v h => ?_,
          fun v h => List.mem_cons_of_mem _ (h₃ v h), fun a d b hab hd v hva hvd => ?_⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨r, List.mem_cons_self, c, rfl⟩
          · rcases h₂ v h with h | ⟨r', hr', c', e⟩
            · exact .inl h
            · exact .inr ⟨r', List.mem_cons_of_mem _ hr', c', e⟩
        · cases a with
          | nil => cases hva
          | cons x a =>
            simp only [List.cons_append, List.cons.injEq] at hab
            obtain ⟨rfl, hab⟩ := hab
            rcases List.mem_cons.1 hva with rfl | hva
            · rw [isDoc_docToken] at hvd; cases hvd
            · exact h₄ a d b hab hd v hva hvd
      cases vs with
      | nil =>
        have hp : precedes r e = true := by simp [precedes, he]
        exact first (if rs.head?.any (precedes · e) then none else some e.class_)
          (by simp only [List.nil_append, merge, hp, ite_true])
      | cons u vs =>
        by_cases hp : precedes r u = true
        · exact first (if rs.head?.any (precedes · u) then none else some u.class_)
            (by simp only [List.cons_append, merge, hp, ite_true])
        · simp only [List.length_cons] at hf
          obtain ⟨ms, h₁, h₂, h₃, h₄⟩ := ih (r :: rs) vs (by simp only [List.length_cons]; omega)
            hne hs fun v h => hv v (List.mem_cons_of_mem _ h)
          refine ⟨u :: ms, by simp only [List.cons_append, merge, hp, h₁]; rfl,
            fun v h => ?_, fun v h => ?_, fun a d b hab hd v hva hvd => ?_⟩
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl List.mem_cons_self
            · exact (h₂ v h).imp_left (List.mem_cons_of_mem _)
          · rcases List.mem_cons.1 h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (h₃ v h)
          · cases a with
            | nil => cases hva
            | cons x a =>
              simp only [List.cons_append, List.cons.injEq] at hab
              obtain ⟨rfl, hab⟩ := hab
              rcases List.mem_cons.1 hva with rfl | hva
              · -- The first run comes after this token, and so do the runs after it.
                obtain ⟨d₀, r₀, rfl⟩ := List.exists_cons_of_ne_nil fun e =>
                  hne (e ▸ List.mem_cons_self)
                have h0 : v.offset ≤ (docToken ts (d₀ :: r₀) none).offset := by
                  simp only [precedes, List.head?_cons, Option.any_some, Bool.or_eq_true,
                    decide_eq_true_eq, not_or] at hp
                  show v.offset ≤ d₀.offset
                  omega
                rcases h₂ d (by rw [hab]; simp) with h | ⟨r', hr', c, rfl⟩
                · rw [hv d (List.mem_cons_of_mem _ h)] at hd; cases hd
                · show v.offset ≤ (docToken ts r' none).offset
                  rcases List.mem_cons.1 hr' with rfl | hr'
                  · exact h0
                  · exact Nat.le_trans h0 (hs'.1 r' hr')
              · exact h₄ a d b hab hd v hva hvd

end Stilt.Grammar
