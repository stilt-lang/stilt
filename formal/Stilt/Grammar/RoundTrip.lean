import Stilt.Grammar.Map
import Stilt.Grammar.Parser
import Stilt.Lexical.Printing

/-!
# A tree's text gives the tree back

`print` writes a tree as a text: its tokens, a space after each, on one line, with a
`;` for each separator. `print_parse` shows that parsing that text gives the same
tree. So nothing that a tree leaves out, such as a newline, a comment or the way that
a string's escapes are spelled, can change what a program is.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The tokens that a tree's tokens were read from: `>>` once for its two halves, and nothing for
the end of the file. -/
def written (us : List Seen) : List Tok :=
  us.filterMap fun u => if u.class_ = .secondHalf ∨ u.class_ = .endOfFile then none else some u.tok

/-- A tree's text. -/
def print (f : Forest Term Name Seen) : Text := render (written f.yield)

/-- What a token is, apart from where it is. -/
def Seen.shape (u : Seen) : Class × Tok := (u.class_, u.tok)

/-! ## The parser looks at classes alone -/

def Class.shapeIndex (s : Class × Tok) : Nat := s.1.index

/-- Two texts whose tokens are the same, but for where they are, have the same tree. -/
theorem parseAs_shape {n : Name} {us us' : List Seen} (h : us.map Seen.shape = us'.map Seen.shape)
    {f : Forest Term Name Seen} (hf : parseAs n us = .tree f) :
    ∃ f', parseAs n us' = .tree f' ∧ f'.map Seen.shape = f.map Seen.shape := by
  have hl : us.length = us'.length := by simpa using congrArg List.length h
  have key : ∀ us : List Seen, grammar.run Class.shapeIndex (us.length * (tables.bound + 1)
      + tables.bound + 1) [grammar.rhs n] (us.map Seen.shape)
      = (grammar.run Seen.index (us.length * (tables.bound + 1) + tables.bound + 1)
        [grammar.rhs n] us).map Seen.shape :=
    fun us => Grammar.run_map grammar Class.shapeIndex Seen.shape
  have h₁ := key us
  have h₂ := key us'
  rw [h, hl, h₂] at h₁
  unfold parseAs Grammar.parse at hf ⊢
  rw [hl] at hf
  split at hf
  · rename_i f₀ hr
    cases hf
    rw [hr] at h₁
    cases hr' : grammar.run Seen.index (us'.length * (tables.bound + 1) + tables.bound + 1)
        [grammar.rhs n] us' with
    | done f' rest =>
      rw [hr'] at h₁
      simp only [Result.map, Result.done.injEq, List.map_nil, List.map_eq_nil_iff] at h₁
      obtain ⟨hmap, rfl⟩ := h₁
      exact ⟨f', rfl, hmap⟩
    | stuck rest => rw [hr'] at h₁; cases h₁
    | shallow => rw [hr'] at h₁; cases h₁
  · cases hf
  · cases hf
  · cases hf

/-! ## The classes of tokens depend on the tokens alone -/

theorem classifyFrom_shape {ts ts' : List Placed} (h : ts.map Placed.tok = ts'.map Placed.tok)
    (b : List Tok) (qs : List Bool) :
    (classifyFrom b qs ts).map Seen.shape = (classifyFrom b qs ts').map Seen.shape := by
  induction ts generalizing ts' b qs with
  | nil =>
    cases ts' with
    | nil => rfl
    | cons _ _ => cases h
  | cons t ts ih =>
    cases ts' with
    | nil => cases h
    | cons t' ts' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      simp only [classifyFrom, List.map_append, List.map_map, h₁]
      rw [ih h₂]
      have : ts.map (·.tok) = ts'.map (·.tok) := h₂
      rw [this]
      rfl

theorem classify_shape {eof eof' : Nat × Nat} {ts ts' : List Placed}
    (h : ts.map Placed.tok = ts'.map Placed.tok) :
    (classify eof ts).map Seen.shape = (classify eof' ts').map Seen.shape := by
  simp [classify, classifyFrom_shape h, Seen.shape]

theorem classes_spec (quoted : Bool) (t : Tok) (ts : List Tok) :
    (∃ c, classes quoted t ts = [c] ∧ c ≠ .secondHalf ∧ c ≠ .endOfFile)
      ∨ classes quoted t ts = [.firstHalf, .secondHalf] := by
  have lower : ∀ w, lowerClass w ts ≠ .secondHalf ∧ lowerClass w ts ≠ .endOfFile := by
    intro w
    unfold lowerClass
    by_cases h : ts.head? = some (.punct .colon) <;>
      simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
      repeat' split
    all_goals simp
  have name : ∀ ts, braceName ts ≠ .secondHalf ∧ braceName ts ≠ .endOfFile := by
    intro ts
    unfold braceName
    split <;> simp
  have brace : braceClass ts ≠ .secondHalf ∧ braceClass ts ≠ .endOfFile := by
    unfold braceClass
    repeat' split
    all_goals first | exact name _ | simp
  have dollar : dollarClass quoted ts ≠ .secondHalf ∧ dollarClass quoted ts ≠ .endOfFile := by
    unfold dollarClass
    repeat' split
    all_goals simp
  cases t with
  | lower w => exact .inl ⟨_, rfl, lower w⟩
  | upper w => refine .inl ⟨_, rfl, ?_⟩; split <;> simp
  | punct p =>
    cases p with
    | shr => exact .inr rfl
    | lbrace => exact .inl ⟨_, rfl, brace⟩
    | dollar => exact .inl ⟨_, rfl, dollar⟩
    | _ => exact .inl ⟨_, rfl, by simp, by simp⟩
  | _ => exact .inl ⟨_, rfl, by simp, by simp⟩

theorem written_classifyFrom (b : List Tok) (qs : List Bool) (ts : List Placed) :
    written (classifyFrom b qs ts) = ts.map Placed.tok := by
  induction ts generalizing b qs with
  | nil => rfl
  | cons t ts ih =>
    have ih := ih (t.tok :: b.take 1) (quotes b t.tok qs)
    simp only [written] at ih
    simp only [classifyFrom, written, List.filterMap_append, ih, List.map_cons]
    rcases classes_spec (qs.head? = some true) t.tok (ts.map (·.tok)) with ⟨c, hc, h₁, h₂⟩ | hc
    · simp [hc, h₁, h₂]
    · simp [hc]

/-- The tokens of a text are those that its tree is written with. -/
theorem written_classify (eof : Nat × Nat) (ts : List Placed) :
    written (classify eof ts) = ts.map Placed.tok := by
  have := written_classifyFrom [] [] ts
  simp only [written] at this
  simp [classify, written, this]

/-! ## Separators change nothing around them -/

theorem nested_semi {ts : List Tok} : ∀ {ds : List Nat}, Nested ds (.sep :: ts) ↔ Nested ds ts := by
  intro ds
  have hb : ∀ ds, bump .semi ds = ds := by
    intro ds
    cases ds with
    | nil => rfl
    | cons d ds => rfl
  constructor
  · intro h
    cases h with
    | plain hp _ => cases hp
    | punct _ h => rwa [hb] at h
  · intro h
    exact .punct (fun _ => ⟨by decide, by decide⟩) (by rwa [hb])

/-- Tokens nest without a separator that stands among them. -/
theorem nested_remove {u v : List Tok} : ∀ {ds : List Nat}, Nested ds (u ++ .sep :: v) →
    Nested ds (u ++ v) := by
  induction u with
  | nil => exact fun h => nested_semi.1 h
  | cons t u ih =>
    intro ds h
    rw [List.cons_append] at h ⊢
    generalize hx : u ++ Tok.sep :: v = x at h
    cases h with
    | plain hp h => subst hx; exact .plain hp (ih h)
    | punct hi h => subst hx; exact .punct hi (ih h)
    | head h => subst hx; exact .head (ih h)
    | mid h => subst hx; exact .mid (ih h)
    | tail h => subst hx; exact .tail (ih h)
    | formatMid h =>
      cases u with
      | nil => cases hx
      | cons a u =>
        cases hx
        exact .formatMid (ih h)
    | formatTail h =>
      cases u with
      | nil => cases hx
      | cons a u =>
        cases hx
        exact .formatTail (ih h)

/-- Tokens nest with a separator after one that isn't a format spec. -/
theorem nested_insert {u v : List Tok} {t : Tok} (ht : ∀ s, t ≠ .format s) :
    ∀ {ds : List Nat}, Nested ds (u ++ t :: v) → Nested ds (u ++ t :: .sep :: v) := by
  induction u with
  | nil =>
    intro ds h
    rw [List.nil_append] at h ⊢
    cases h with
    | plain hp h => exact .plain hp (nested_semi.2 h)
    | punct hi h => exact .punct hi (nested_semi.2 h)
    | head h => exact .head (nested_semi.2 h)
    | mid h => exact .mid (nested_semi.2 h)
    | tail h => exact .tail (nested_semi.2 h)
    | formatMid h => exact absurd rfl (ht _)
    | formatTail h => exact absurd rfl (ht _)
  | cons a u ih =>
    intro ds h
    rw [List.cons_append] at h ⊢
    generalize hx : u ++ t :: v = x at h
    cases h with
    | plain hp h => subst hx; exact .plain hp (ih h)
    | punct hi h => subst hx; exact .punct hi (ih h)
    | head h => subst hx; exact .head (ih h)
    | mid h => subst hx; exact .mid (ih h)
    | tail h => subst hx; exact .tail (ih h)
    | formatMid h =>
      cases u with
      | nil => cases hx; exact .formatMid (ih h)
      | cons b u => cases hx; exact .formatMid (ih h)
    | formatTail h =>
      cases u with
      | nil => cases hx; exact .formatTail (ih h)
      | cons b u => cases hx; exact .formatTail (ih h)

/-- The tokens other than separators. -/
def solid (ts : List Tok) : List Tok := ts.filter (· ≠ .sep)

theorem solid_cons (t : Tok) (ts : List Tok) :
    solid (t :: ts) = if t = .sep then solid ts else t :: solid ts := by
  by_cases h : t = .sep <;> simp [solid, h]

theorem solid_append (u v : List Tok) : solid (u ++ v) = solid u ++ solid v :=
  List.filter_append ..

theorem inserted_spec {u ts out : List Placed} (h : Inserted u ts out) :
    solid (out.map Placed.tok) = solid (ts.map Placed.tok)
      ∧ ∀ (x : List Tok) (ds : List Nat), Nested ds (x ++ ts.map Placed.tok) →
          Nested ds (x ++ out.map Placed.tok) := by
  induction h with
  | done => exact ⟨rfl, fun _ _ h => h⟩
  | @terminated u v out t ht _ ih =>
    refine ⟨?_, fun x ds hn => ?_⟩
    · have : (terminator t).tok = .sep := rfl
      simp only [List.map_cons, solid_cons, this, ite_true, ih.1]
    · have hf : ∀ s, t.tok ≠ .format s := by
        intro s hs
        have := ht.ends
        rw [hs] at this
        cases this
      have := ih.2 (x ++ [t.tok, .sep]) ds (by simpa using nested_insert hf hn)
      simpa [terminator] using this
  | @goesOn u v out t _ _ ih =>
    refine ⟨?_, fun x ds hn => ?_⟩
    · simp only [List.map_cons, solid_cons, ih.1]
    · simpa using ih.2 (x ++ [t.tok]) ds (by simpa using hn)

theorem ignores_spec {ts us : List Tok} (h : Ignores ts us) :
    solid us = solid ts ∧ ∀ ds, Nested ds ts → Nested ds us := by
  cases h with
  | start => exact ⟨by simp [solid_cons], fun ds h => nested_semi.1 h⟩
  | @after u v a _ =>
    refine ⟨by simp [solid_append, solid_cons], fun ds h => ?_⟩
    have := nested_remove (u := u ++ [a]) (v := v) (by simpa using h)
    simpa using this
  | @close u v => exact ⟨by simp [solid_append, solid_cons], fun ds h => nested_remove h⟩
  | stop => exact ⟨by simp [solid_append, solid_cons, show solid [] = [] from rfl], fun ds h => by simpa using nested_remove (v := []) h⟩

theorem ignored_spec {ts us : List Tok} (h : Ignored ts us) :
    solid us = solid ts ∧ ∀ ds, Nested ds ts → Nested ds us := by
  induction h with
  | refl => exact ⟨rfl, fun _ h => h⟩
  | step h _ ih =>
    have := ignores_spec h
    exact ⟨ih.1.trans this.1, fun ds hn => ih.2 ds (this.2 ds hn)⟩

theorem marks_solid (ts : List Tok) : ts.flatMap Tok.marks = (solid ts).flatMap Tok.marks := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [solid_cons, List.flatMap_cons, ih]
    split
    · rename_i h
      rw [h]
      rfl
    · rw [List.flatMap_cons]

theorem marks_eq (ts : List Placed) : marks ts = (ts.map Placed.tok).flatMap Tok.marks := by
  simp [marks, List.flatMap_map]

/-! ## A text on one line -/

theorem place_bare {ps : List Piece} (h : Bare ps) (o l : Nat) :
    (∀ t ∈ place o l ps, t.line = l) ∧ docComments o l ps = [] := by
  induction ps generalizing o with
  | nil => exact ⟨by simp [place], rfl⟩
  | cons p ps ih =>
    have hps : Bare ps := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rcases h p List.mem_cons_self with rfl | ⟨t, w, rfl⟩
    · exact ih hps _
    · exact ⟨by simpa [place] using (ih hps _).1, (ih hps _).2⟩

theorem insert_line {ts : List Placed} {l : Nat} (h : ∀ t ∈ ts, t.line = l)
    (ho : Ordered ts) : insert ts = ts := by
  have : ∀ (ts u : List Placed), (∀ t ∈ ts, t.line = l) → Inserted u ts ts := by
    intro ts
    induction ts with
    | nil => exact fun _ _ => .done
    | cons t ts ih =>
      intro u h
      refine .goesOn (fun hn => ?_) (ih _ fun v hv => h v (List.mem_cons_of_mem _ hv))
      obtain ⟨n, w, rfl, hlt, _⟩ := hn.next
      have := h t List.mem_cons_self
      have := h n (by simp)
      omega
  exact (insert_iff ho).2 (this ts [] h)

/-! ## The round trip -/

theorem read_plain {cs : Text} {ps : List Piece} (hl : Lexes {} cs ps)
    (hd : docComments 0 1 ps = []) :
    read cs = classify (endOfFile (place 0 1 ps)) (grammarTokens (place 0 1 ps)) := by
  simp only [read, placed, lexes_iff.2 hl, before, hd, runs]
  cases (classify (endOfFile (place 0 1 ps)) (grammarTokens (place 0 1 ps))).length <;> rfl

/-- A file that has a tree has no error before it. -/
theorem parseFile_eq_tree {cs : Text} {f : Forest Term Name Seen} (h : parseFile cs = .tree f) :
    tooDeep (placed cs) = none ∧ (lex cs).2 = none ∧ parseAs .file (read cs) = .tree f := by
  unfold parseFile at h
  split at h
  · cases h
  · rename_i hn
    simp only at h
    split at h
    · cases h
    · rename_i he hf
      cases h
      have hlex : (lex cs).2 = none := by
        have := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 he).1).1
        unfold lexicalErrors at this
        split at this
        · assumption
        · cases this
      rw [hlex] at hn
      exact ⟨hn, hlex, parseTokens_eq_tree.1 hf⟩
    · cases h

/-- A file whose tree is `f`, and that has no doc comment, has the same tree when it is written as
the tokens of `f`. -/
theorem print_parse {cs : Text} {f : Forest Term Name Seen} (h : parseFile cs = .tree f)
    (hd : docComments 0 1 (lex cs).1 = []) :
    ∃ f', parseFile (print f) = .tree f' ∧ f'.map Seen.shape = f.map Seen.shape := by
  obtain ⟨hn, hlex, htree⟩ := parseFile_eq_tree h
  obtain ⟨ps, hps⟩ : ∃ ps, lex cs = (ps, none) := ⟨_, Prod.ext rfl hlex⟩
  have hl := lexes_iff.1 hps
  rw [hps] at hd
  have hdeep : tooDeep (place 0 1 ps) = none := by simpa [placed, hps] using hn
  rw [read_plain hl hd] at htree
  -- The tokens that the parser reads are the text's, but for separators.
  obtain ⟨out, hi, hg, hs⟩ := grammarTokens_eq cs
  simp only [placed, hps] at hi hg hs
  let gs := (grammarTokens (place 0 1 ps)).map Placed.tok
  have htoks : (place 0 1 ps).map Placed.tok = tokens ps := place_tokens 0 1 ps
  have hsolid : solid gs = solid (tokens ps) := by
    rw [(ignored_spec hg).1, (inserted_spec hi).1, htoks]
  have hnest : Nested [] gs := by
    refine (ignored_spec hg).2 [] ?_
    simpa using (inserted_spec hi).2 [] [] (by simpa [htoks, depths] using hl.nested)
  have hvalid : ∀ t ∈ gs, t.Valid := by
    intro t ht
    by_cases he : t = .sep
    · subst he
      trivial
    · have : t ∈ solid gs := by simp [solid, ht, he]
      rw [hsolid] at this
      exact hl.valid t (List.mem_filter.1 this).1
  have hwritten : written f.yield = gs := by
    rw [(parseAs_eq_tree.1 htree).1.2.2, written_classify]
  -- That text is read as those tokens, on one line.
  obtain ⟨qs, hq, hqt, hbare⟩ := lexes_render hnest hvalid {} rfl rfl
  obtain ⟨hline, hdocs⟩ := place_bare hbare 0 1
  have hsame : (grammarTokens (place 0 1 qs)).map Placed.tok = gs := by
    rw [grammarTokens, insert_line hline (place_isOrdered 0 1 qs), drop, dropFrom_map,
      place_tokens, hqt]
    exact (ignored_iff.1 ⟨.refl, hs⟩).symm
  have hshallow : tooDeep (place 0 1 qs) = none := by
    rw [tooDeep_eq_none] at hdeep ⊢
    rwa [marks_eq, place_tokens, hqt, marks_solid, hsolid, ← marks_solid, ← htoks, ← marks_eq]
  obtain ⟨f', hf', hmap⟩ :=
    parseAs_shape (classify_shape (eof' := endOfFile (place 0 1 qs)) (hsame.symm : gs = _)) htree
  have hf' := parseTokens_eq_tree.2 hf'
  refine ⟨f', ?_, hmap⟩
  have hprint : print f = render gs := by rw [print, hwritten]
  have hlex := lexes_iff.2 hq
  rw [hprint]
  simp [parseFile, placed, before, hlex, hshallow, read_plain hq hdocs, hf', hdocs, lexicalErrors,
    grammarErrors]

end Stilt.Grammar
