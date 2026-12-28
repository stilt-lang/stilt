import Stilt.Grammar.PartLines

/-!
# What reading in parts needs of the lexer

`textReader_laws`: the lexer and the parser of this model are what `Stilt.Recovery` takes as
given, so what it proves holds of the texts of Stilt. Reading a text in parts ends
(`resumes_later`), and a text without a syntax error is read whole (`read_clean`).

The doc comments above a declaration are alone on their lines, where the lexer finds no token and
no error. So reading never resumes at or before what broke.
-/

namespace Stilt.Grammar

open Stilt.Lexical Stilt.Recovery

/-! ## The tokens that the parser reads -/

theorem mem_before {f : Option Fault} {o : Nat} {ts : List Placed} {t : Placed} :
    t ∈ Lexical.before (f.map fun f => { f with offset := o + f.offset }) ts
      ↔ t ∈ ts ∧ ∀ g, f = some g → t.offset < o + g.offset := by
  cases f <;> simp [Lexical.before]

theorem insertFrom_mem (ts : List Placed) : ∀ bs marked,
    (∀ t ∈ insertFrom bs marked ts, ∃ t' ∈ ts, t.line = t'.line)
      ∧ ∀ t ∈ ts, t ∈ insertFrom bs marked ts := by
  induction ts with
  | nil => intro _ _; exact ⟨by simp [insertFrom], by simp⟩
  | cons u ts ih =>
    intro bs marked
    obtain ⟨h₁, h₂⟩ := ih (u.tok.marks.foldl step bs) (nextMarked marked u ts)
    have rest : ∀ t ∈ insertFrom (u.tok.marks.foldl step bs) (nextMarked marked u ts) ts,
        ∃ t' ∈ u :: ts, t.line = t'.line := fun t h =>
      let ⟨t', h', e⟩ := h₁ t h
      ⟨t', List.mem_cons_of_mem _ h', e⟩
    have self : ∃ t' ∈ u :: ts, u.line = t'.line := ⟨u, List.mem_cons_self, rfl⟩
    simp only [insertFrom]
    split
    · refine ⟨fun t h => ?_, fun t h => ?_⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact self
        · rcases List.mem_cons.1 h with rfl | h
          · exact self
          · exact rest t h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h₂ t h))
    · refine ⟨fun t h => ?_, fun t h => ?_⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact self
        · exact rest t h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h₂ t h)

theorem dropFrom_mem (ts : List Placed) : ∀ fresh,
    (∀ t ∈ dropFrom Placed.tok fresh ts, t ∈ ts)
      ∧ ∀ t ∈ ts, t.tok ≠ .sep → t ∈ dropFrom Placed.tok fresh ts := by
  induction ts with
  | nil => intro _; exact ⟨by simp [dropFrom], by simp⟩
  | cons u ts ih =>
    intro fresh
    simp only [dropFrom]
    split
    · rename_i hu
      have later : ∀ t ∈ u :: ts, t.tok ≠ .sep → t ∈ ts := fun t h hs => by
        rcases List.mem_cons.1 h with rfl | h
        · exact absurd hu hs
        · exact h
      split
      · exact ⟨fun t h => List.mem_cons_of_mem _ ((ih fresh).1 t h),
          fun t h hs => (ih fresh).2 t (later t h hs) hs⟩
      · exact ⟨fun t h => (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self)
            fun h => List.mem_cons_of_mem _ ((ih true).1 t h),
          fun t h hs => List.mem_cons_of_mem _ ((ih true).2 t (later t h hs) hs)⟩
    · exact ⟨fun t h => (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self)
          fun h => List.mem_cons_of_mem _ ((ih _).1 t h),
        fun t h hs => (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self)
          fun h => List.mem_cons_of_mem _ ((ih _).2 t h hs)⟩

/-- Each token of the grammar is on the line of a token of the text, and has every token of the
text but separators. -/
theorem grammarTokens_mem (ts : List Placed) : (∀ t ∈ grammarTokens ts, ∃ t' ∈ ts, t.line = t'.line)
    ∧ ∀ t ∈ ts, t.tok ≠ .sep → t ∈ grammarTokens ts :=
  ⟨fun t h => (insertFrom_mem ts _ _).1 t ((dropFrom_mem _ _).1 t h),
    fun t h hs => (dropFrom_mem _ _).2 t ((insertFrom_mem ts _ _).2 t h) hs⟩

theorem classes_plain (quoted : Bool) (t : Tok) (ts : List Tok) :
    classes quoted t ts ≠ [] ∧ ∀ c ∈ classes quoted t ts, c ≠ .doc ∧ c ≠ .strayDoc := by
  rcases classes_cases quoted t ts with ⟨c, e, hc⟩ | rfl
  · rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    exact ⟨by simp, by simpa using hc.2.2⟩
  · exact ⟨by simp [classes], by simp [classes]⟩

theorem classifyFrom_mem (ts : List Placed) : ∀ before qs,
    (∀ v ∈ classifyFrom before qs ts, isDoc v = false
        ∧ ∃ t ∈ ts, v.line = t.line ∧ v.offset = t.offset)
      ∧ ∀ t ∈ ts, ∃ v ∈ classifyFrom before qs ts, v.line = t.line ∧ v.offset = t.offset := by
  induction ts with
  | nil => intro _ _; exact ⟨by simp [classifyFrom], by simp⟩
  | cons u ts ih =>
    intro before qs
    obtain ⟨h₁, h₂⟩ := ih (u.tok :: before.take 1) (quotes before u.tok qs)
    obtain ⟨hne, hc⟩ := classes_plain (qs.head? = some true) u.tok (ts.map (·.tok))
    simp only [classifyFrom]
    refine ⟨fun v h => ?_, fun t h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 h
        have := hc c hc'
        exact ⟨by simp [isDoc, this], u, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨h, t, ht, e⟩ := h₁ v h
        exact ⟨h, t, List.mem_cons_of_mem _ ht, e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨c, cs, e⟩ := List.exists_cons_of_ne_nil hne
        exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨c, by rw [e]; exact List.mem_cons_self,
          rfl⟩), rfl, rfl⟩
      · obtain ⟨v, hv, e⟩ := h₂ t h
        exact ⟨v, List.mem_append_right _ hv, e⟩

/-- What the parser reads of a text: the tokens and the doc comments that no lexical error comes
before, in the order of the text, and the end of the file. -/
theorem readFrom_spec (o l : Nat) (w : Text) : ∃ ms e, readFrom o l w = ms ++ [e]
    ∧ (∀ v ∈ ms, isDoc v = false → ∃ t ∈ place o l (lex w).1, v.line = t.line)
    ∧ (∀ v ∈ ms, isDoc v → ∃ d ∈ docComments o l (lex w).1, v.line = d.line
        ∧ v.offset = d.offset ∧ ∀ g, (lex w).2 = some g → d.offset < o + g.offset)
    ∧ (∀ t ∈ place o l (lex w).1, t.tok ≠ .sep →
        (∀ g, (lex w).2 = some g → t.offset < o + g.offset) →
        ∃ v ∈ ms, isDoc v = false ∧ v.line = t.line ∧ v.offset = t.offset)
    ∧ ∀ a d b, ms = a ++ d :: b → isDoc d → ∀ v ∈ a, isDoc v = false → v.offset ≤ d.offset := by
  have hb : ∀ t, t ∈ Lexical.before ((lex w).2.map fun f => { f with offset := o + f.offset })
      (place o l (lex w).1) ↔ _ := fun t => mem_before
  have hd : ∀ d, d ∈ (docComments o l (lex w).1).filter (fun d =>
      ((lex w).2.map fun f => { f with offset := o + f.offset }).all fun f => d.offset < f.offset)
      ↔ d ∈ docComments o l (lex w).1 ∧ ∀ g, (lex w).2 = some g → d.offset < o + g.offset := by
    intro d
    cases (lex w).2 <;> simp
  have hs := (docs_ordered (lex w).1 o l).2.filter fun d =>
    ((lex w).2.map fun f => { f with offset := o + f.offset }).all fun f => d.offset < f.offset
  unfold readFrom
  simp only
  generalize Lexical.before ((lex w).2.map fun f => { f with offset := o + f.offset })
    (place o l (lex w).1) = ts at hb ⊢
  generalize (docComments o l (lex w).1).filter (fun d =>
    ((lex w).2.map fun f => { f with offset := o + f.offset }).all fun f => d.offset < f.offset)
    = ds at hd hs ⊢
  generalize (if ts = [] then (o, l) else endOfFile ts) = eof
  obtain ⟨hg, hk⟩ := grammarTokens_mem ts
  obtain ⟨hc, hh⟩ := classifyFrom_mem (grammarTokens ts) [] []
  obtain ⟨ms, h₁, h₂, h₃, h₄⟩ := merge_spec ts
    (e := { class_ := .endOfFile, tok := .sep, offset := eof.1, line := eof.2 }) rfl
    ((runs ts ds).length + (classify eof (grammarTokens ts)).length) (runs ts ds)
    (classifyFrom [] [] (grammarTokens ts)) (by simp [classify]; omega) (runs_ne_nil ts ds)
    (runs_sorted hs) fun v h => (hc v h).1
  refine ⟨ms, _, h₁, fun v h hv => ?_, fun v h hv => ?_, fun t h hsep hf => ?_, h₄⟩
  · rcases h₂ v h with h | ⟨r, _, c, rfl⟩
    · obtain ⟨_, t, ht, e, _⟩ := hc v h
      obtain ⟨t', ht', e'⟩ := hg t ht
      exact ⟨t', ((hb t').1 ht').1, e.trans e'⟩
    · rw [isDoc_docToken] at hv; cases hv
  · rcases h₂ v h with h | ⟨r, hr, c, rfl⟩
    · rw [(hc v h).1] at hv; cases hv
    · obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil fun e => runs_ne_nil ts ds (e ▸ hr)
      have hm : d ∈ ds := by
        rw [← runs_flatten ts ds]
        exact List.mem_flatten.2 ⟨_, hr, List.mem_cons_self⟩
      exact ⟨d, ((hd d).1 hm).1, rfl, rfl, ((hd d).1 hm).2⟩
  · obtain ⟨v, hv, e⟩ := hh t (hk t ((hb t).2 ⟨h, hf⟩) hsep)
    exact ⟨v, h₃ v hv, (hc v hv).1, e⟩

/-! ## The tokens that cutting sees -/

theorem kindOf_doc (u : Seen) (next : List Seen) : kindOf u next = .doc ↔ isDoc u = true := by
  cases h : isDoc u with
  | true => simp [kindOf, h]
  | false =>
    refine ⟨fun e => ?_, nofun⟩
    simp only [kindOf, h, Bool.false_eq_true, ite_false] at e
    have two : ∀ (c : Prop) [Decidable c], (if c then Kind.foreign else .other) ≠ .doc := by
      intro c _
      split <;> simp
    repeat' split at e
    all_goals first | exact (two _ e).elim | cases e

theorem wordsOf_seen (start : Nat → Bool) (stop : Option Seen) (us : List Seen) :
    (wordsOf start stop us).map (·.val.seen) = us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [wordsOf, ih]

theorem wordsOf_kind (start : Nat → Bool) (stop : Option Seen) (us : List Seen) :
    ∀ t ∈ wordsOf start stop us, t.line = t.val.seen.line
      ∧ (t.kind = .doc ↔ isDoc t.val.seen = true) := by
  induction us with
  | nil => simp [wordsOf]
  | cons u us ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨rfl, kindOf_doc u us⟩
    · exact ih t ht

theorem lexFrom_tokens (cs : Text) (n : Nat) : ∃ start stop, (lexFrom cs n).1
    = wordsOf start stop (readFrom (lineStart cs n) n (fromLine cs n)).dropLast :=
  ⟨_, _, rfl⟩

/-- What `readFrom_spec` says, of the tokens that cutting sees. -/
theorem lexFrom_spec (cs : Text) (n : Nat) :
    (∀ t ∈ (lexFrom cs n).1, t.kind ≠ .doc →
        ∃ p ∈ place (lineStart cs n) n (lex (fromLine cs n)).1, t.line = p.line)
    ∧ (∀ t ∈ (lexFrom cs n).1, t.kind = .doc →
        ∃ d ∈ docComments (lineStart cs n) n (lex (fromLine cs n)).1, t.line = d.line
          ∧ t.val.seen.offset = d.offset
          ∧ ∀ g, (lex (fromLine cs n)).2 = some g → d.offset < lineStart cs n + g.offset)
    ∧ (∀ p ∈ place (lineStart cs n) n (lex (fromLine cs n)).1, p.tok ≠ .sep →
        (∀ g, (lex (fromLine cs n)).2 = some g → p.offset < lineStart cs n + g.offset) →
        ∃ t ∈ (lexFrom cs n).1, t.kind ≠ .doc ∧ t.line = p.line
          ∧ t.val.seen.offset = p.offset)
    ∧ ∀ a d b, (lexFrom cs n).1 = a ++ d :: b → d.kind = .doc → ∀ t ∈ a, t.kind ≠ .doc →
        t.val.seen.offset ≤ d.val.seen.offset := by
  obtain ⟨ms, e, hr, h₁, h₂, h₃, h₄⟩ := readFrom_spec (lineStart cs n) n (fromLine cs n)
  obtain ⟨start, stop, hl⟩ := lexFrom_tokens cs n
  rw [hr, List.dropLast_concat] at hl
  have hk := wordsOf_kind start stop ms
  have hm := wordsOf_seen start stop ms
  rw [← hl] at hk hm
  have mem : ∀ t ∈ (lexFrom cs n).1, t.val.seen ∈ ms := fun t h => by
    rw [← hm]; exact List.mem_map.2 ⟨t, h, rfl⟩
  have plain : ∀ t ∈ (lexFrom cs n).1, t.kind ≠ .doc → isDoc t.val.seen = false := fun t h hd => by
    simpa using fun e => hd ((hk t h).2.2 e)
  refine ⟨fun t h hd => ?_, fun t h hd => ?_, fun p h hs hf => ?_, fun a d b h hd t ht hn => ?_⟩
  · obtain ⟨p, hp, e⟩ := h₁ _ (mem t h) (plain t h hd)
    exact ⟨p, hp, (hk t h).1.trans e⟩
  · obtain ⟨d, hd, e, h'⟩ := h₂ _ (mem t h) ((hk t h).2.1 hd)
    exact ⟨d, hd, (hk t h).1.trans e, h'⟩
  · obtain ⟨v, hv, hd, e, e'⟩ := h₃ p h hs hf
    rw [← hm] at hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact ⟨t, ht, fun e => by (rw [(hk t ht).2.1 e] at hd; cases hd), (hk t ht).1.trans e, e'⟩
  · have hdm : d ∈ (lexFrom cs n).1 := by rw [h]; simp
    have htm : t ∈ (lexFrom cs n).1 := by rw [h]; exact List.mem_append_left _ ht
    exact h₄ (a.map (·.val.seen)) d.val.seen (b.map (·.val.seen)) (by rw [← hm, h]; simp)
      ((hk d hdm).2.1 hd) _ (List.mem_map.2 ⟨t, ht, rfl⟩) (plain t htm hn)

/-! ## A part that holds doc comments alone -/

variable {α : Type}

theorem cut_docs (ts : List (Token α)) : ∀ n s, (∀ t ∈ (cut n s ts).1, t.kind = .doc) →
    s = false ∨ (cut n s ts).1 ≠ [] → (cut n s ts).2 = [] := by
  induction ts with
  | nil => intro _ _ _ _; rfl
  | cons t ts ih =>
    intro n s
    simp only [cut]
    split
    · rename_i h
      intro _ hs
      rcases hs with rfl | hs
      · simp at h
      · exact absurd rfl hs
    · intro hd _
      exact ih _ _ (fun u hu => hd u (List.mem_cons_of_mem _ hu))
        (.inl (by simp [hd t List.mem_cons_self]))

theorem cut_docs_later (ts : List (Token α)) : ∀ n s, ∀ p ∈ (cut n s ts).2,
    (∀ t ∈ p, t.kind = .doc) → ∃ a, ts = a ++ p := by
  induction ts with
  | nil => intro _ _ p hp; simp [cut] at hp
  | cons t ts ih =>
    intro n s p hp hd
    simp only [cut] at hp
    split at hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨[], ?_⟩
        have h := cut_docs ts (t.depth n) (t.kind = .sep)
          (fun u hu => hd u (List.mem_cons_of_mem _ hu))
          (.inl (by simp [hd t List.mem_cons_self]))
        have hf := cut_flatten ts (t.depth n) (t.kind = .sep)
        rw [h] at hf
        simpa using hf.symm
      · obtain ⟨a, e⟩ := ih _ _ p hp hd
        exact ⟨t :: a, congrArg (t :: ·) e⟩
    · obtain ⟨a, e⟩ := ih _ _ p hp hd
      exact ⟨t :: a, congrArg (t :: ·) e⟩

/-- A part that holds only doc comments is the last: a declaration after them would be in it. -/
theorem parts_docs {ts p : List (Token α)} (h : p ∈ parts ts) (hne : p ≠ [])
    (hd : ∀ t ∈ p, t.kind = .doc) : ∃ a, ts = a ++ p := by
  rcases List.mem_cons.1 h with rfl | h
  · have h := cut_docs ts 0 false hd (.inl rfl)
    have hf := cut_flatten ts 0 false
    rw [h] at hf
    exact ⟨[], by simpa using hf.symm⟩
  · exact cut_docs_later ts 0 false p h hd

/-! ## The laws -/

theorem docsAbove_le (cs : Text) : ∀ m, docsAbove cs m ≤ m
  | 0 => Nat.le_refl _
  | 1 => Nat.le_refl _
  | n + 2 => by
    unfold docsAbove
    split
    · exact Nat.le_succ_of_le (docsAbove_le cs (n + 1))
    · exact Nat.le_refl _

theorem docsAbove_lines (cs : Text) : ∀ m k, docsAbove cs m ≤ k → k < m →
    isDocLine (lineText cs k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, k, h, h' => by simp only [docsAbove] at h; omega
  | n + 2, k, h, h' => by
    unfold docsAbove at h
    split at h
    · rename_i hd
      by_cases e : k = n + 1
      · exact e ▸ hd
      · exact docsAbove_lines cs (n + 1) k h (by omega)
    · omega

/-- The lines of what the lexer reads from a line on are lines of the text. -/
theorem line_bound {cs : Text} {n : Nat} (hn : 1 ≤ n) {u v : Text}
    (h : (lex (fromLine cs n)).1.flatMap Piece.text = u ++ v)
    (hne : (lex (fromLine cs n)).1 ≠ []) : n + u.count '\n' ≤ cs.count '\n' + 1 := by
  obtain ⟨r, hr, _⟩ := lex_prefix (fromLine cs n)
  rw [h] at hr
  have hu : u.count '\n' ≤ (fromLine cs n).count '\n' := by
    rw [hr]; simp only [List.count_append]; omega
  match n, hn with
  | 1, _ =>
    have h₁ : fromLine cs 1 = cs := rfl
    rw [h₁] at hu
    omega
  | i + 2, _ =>
    have hw : fromLine cs (i + 2) = dropLines (i + 1) cs := rfl
    rcases dropLines_split i cs with e | ⟨x, e, hx⟩
    · rw [hw, e] at hne; exact absurd rfl hne
    · have : cs.count '\n' = i + 1 + (dropLines (i + 1) cs).count '\n' := by
        have := congrArg (List.count '\n') e
        rw [List.count_append, List.count_cons_self, hx] at this
        omega
      rw [hw] at hu
      omega

theorem headLine_eq {p : List (Token α)} {l : Nat} (h : headLine p = some l) :
    (∃ t ∈ p, t.kind ≠ .doc ∧ t.line = l)
      ∨ (∀ t ∈ p, t.kind = .doc) ∧ ∃ t p', p = t :: p' ∧ t.line = l := by
  unfold headLine at h
  split at h
  · rename_i t ht
    cases h
    exact .inl ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, rfl⟩
  · rename_i hn
    refine .inr ⟨fun t ht => by simpa using List.find?_eq_none.1 hn t ht, ?_⟩
    cases p with
    | nil => cases h
    | cons t p => exact ⟨t, p, rfl, by simpa using h⟩

theorem docs_after_head {cs : Text} {n : Nat} (hn : 1 ≤ n) {p : List (Token Word)}
    (hp : p ∈ parts (lexFrom cs n).1) {l : Nat} (hl : headLine p = some l) (hnl : n ≤ l) {m : Nat}
    (hlm : l < m) (hb : beginsPart (lineText cs m)) : l < docsAbove cs m := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lexFrom_spec cs n
  have quiet := fun k (hk : docsAbove cs m ≤ k) (hkm : k < m) (hnk : n ≤ k) =>
    quiet_line hn hnk (docsAbove_lines cs m k hk hkm) (lineStart cs n)
  rcases headLine_eq hl with ⟨t, ht, hd, rfl⟩ | ⟨hall, t, p', rfl, rfl⟩
  · obtain ⟨q, hq, e⟩ := h₁ t (mem_of_mem_parts hp ht) hd
    exact (quiet t.line hle hlm hnl).1 q hq e.symm
  · obtain ⟨a, ha⟩ := parts_docs hp (by simp) hall
    obtain ⟨d, hdm, hdl, hdo, hdf⟩ := h₂ t (mem_of_mem_parts hp List.mem_cons_self)
      (hall t List.mem_cons_self)
    have hby := (lexed (fromLine cs n)).byLines
    obtain ⟨u, v, he, _, huo, hul⟩ := docs_after hby _ _ hdm
    rcases word_line hn (by omega) hb (lineStart cs n) with ⟨g, hg, hlt⟩ | ⟨q, hq, hqm, hqs, hqf⟩
    · -- The lexical error is on one of the lines of doc comments.
      obtain ⟨r, hr, _⟩ := lex_prefix (fromLine cs n)
      have := hdf g hg
      have hc := count_take (u := u) (v := v ++ r) (k := g.offset) (by omega)
      rw [← List.append_assoc, ← he, ← hr] at hc
      exact (quiet _ (by omega) hlt (by omega)).2 g hg rfl
    · -- The declaration's word is a token, before the comments or in the part.
      obtain ⟨x, hx, hxd, hxl, hxo⟩ := h₃ q hq hqs hqf
      rw [ha] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := h₄ a t p' ha (hall t List.mem_cons_self) x hx hxd
        obtain ⟨u', v', he', _, huo', hul'⟩ := place_after hby _ _ hq
        have := before_line he he' (by omega)
        omega
      · exact hxd (hall x hx)

/-- **The lexer and the parser of the model are what reading in parts needs**
(errors.parts, errors.resuming): all that `Stilt.Recovery` proves of a reader holds of a text. -/
theorem textReader_laws (cs : Text) : (textReader cs).Laws := by
  have tokens : ∀ n, 1 ≤ n → ∀ t ∈ (lexFrom cs n).1, n ≤ t.line ∧ t.line ≤ cs.count '\n' + 1 := by
    intro n hn t ht
    obtain ⟨h₁, h₂, _⟩ := lexFrom_spec cs n
    have hby := (lexed (fromLine cs n)).byLines
    have : ∃ u v, (lex (fromLine cs n)).1.flatMap Piece.text = u ++ v
        ∧ (lex (fromLine cs n)).1 ≠ [] ∧ t.line = n + u.count '\n' := by
      by_cases hd : t.kind = .doc
      · obtain ⟨d, hd, e, _⟩ := h₂ t ht hd
        obtain ⟨u, v, h, hne, _, hl⟩ := docs_after hby _ _ hd
        exact ⟨u, v, h, hne, e.trans hl⟩
      · obtain ⟨p, hp, e⟩ := h₁ t ht hd
        obtain ⟨u, v, h, hne, _, hl⟩ := place_after hby _ _ hp
        exact ⟨u, v, h, hne, e.trans hl⟩
    obtain ⟨u, v, h, hne, hl⟩ := this
    have := line_bound hn h hne
    omega
  have fault : ∀ {n l : Nat}, (lexFrom cs n).2 = some l → ∃ g, (lex (fromLine cs n)).2 = some g
      ∧ n + ((fromLine cs n).take g.offset).count '\n' = l := fun h => Option.map_eq_some_iff.1 h
  refine ⟨?_, fun n t ht => ?_, fun n l hl => ?_, docsAbove_le cs, fun n p hp l hl m hlm hb => ?_,
    fun n l hl m hlm hb => ?_⟩
  · have : partError [] = none := by decide +kernel
    show (partError []).map (·.line) = none
    rw [this]; rfl
  · have := tokens (max n 1) (Nat.le_max_right _ _) t ht
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) this.1, this.2⟩
  · obtain ⟨g, _, rfl⟩ := fault hl
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
  · refine docs_after_head (Nat.le_max_right n 1) hp hl ?_ hlm hb
    rcases headLine_eq hl with ⟨t, ht, _, rfl⟩ | ⟨_, t, p', rfl, rfl⟩
    · exact (tokens _ (Nat.le_max_right _ _) t (mem_of_mem_parts hp ht)).1
    · exact (tokens _ (Nat.le_max_right _ _) t (mem_of_mem_parts hp List.mem_cons_self)).1
  · obtain ⟨g, hg, rfl⟩ := fault hl
    refine Nat.lt_of_not_le fun hle => ?_
    exact (quiet_line (Nat.le_max_right n 1) (Nat.le_add_right _ _)
      (docsAbove_lines cs m _ hle hlm) 0).2 g hg rfl

/-- **Reading a text in parts ends** (errors.resuming): each time it resumes, it is at a later
line. -/
theorem text_resumes_later {cs : Text} {n m : Nat} (h : ((textReader cs).stretch n).2 = some m) :
    n < m ∧ m ≤ cs.count '\n' + 1 :=
  resumes_later (textReader_laws cs) h

end Stilt.Grammar
