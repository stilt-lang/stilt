import Stilt.Recovery.Resuming

/-!
# Every declaration with a bracket missing breaks one part

The proof of what `Stilt.Recovery.Resuming` states: `one_for_each`. Its reader, `readerOf`, is one
of the model's own, whose grammar looks at brackets and at the words that begin a declaration.
-/

namespace Stilt.Recovery

variable {last : Nat}

/-! ## What the reader sees of a file -/

theorem Good.append {pre : List Written} {ds : List Written} (h : Good last (pre ++ ds)) :
    Good last ds := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

/-- Everything before the declarations `ds` is on earlier lines. -/
theorem Good.before : ∀ {pre ds : List Written}, Good last (pre ++ ds) → ds ≠ [] →
    ∀ c ∈ pre, c.line < startOf last ds ∧ ∀ t ∈ c.tokens, t.line < startOf last ds
  | c :: pre, ds, h, hds, e, he => by
    have hle : startOf last (pre ++ ds) ≤ startOf last ds := by
      cases pre with
      | nil => exact Nat.le_refl _
      | cons c' pre =>
        have h1 := h.2.start_le
        have h2 := (Good.before (pre := c' :: pre) h.2 hds c' List.mem_cons_self).1
        show c'.start ≤ _
        omega
    rcases List.mem_cons.1 he with rfl | he
    · have h1 : e.line < startOf last (pre ++ ds) := h.start_le.2
      refine ⟨by omega, fun t ht => ?_⟩
      have : t.line < startOf last (pre ++ ds) := (h.token_lines t ht).2
      omega
    · exact Good.before h.2 hds e he

/-- The text from the start of a declaration on holds that declaration and those after it. -/
theorem lex_written {pre ds : List Written} (h : Good last (pre ++ ds)) (hds : ds ≠ []) :
    (readerOf last (pre ++ ds)).lex (startOf last ds) = (ds.flatMap Written.tokens, none) := by
  have h1 : (pre.flatMap Written.tokens).filter (startOf last ds ≤ ·.line) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨c, hc, ht⟩ := List.mem_flatMap.1 ht
    have := (h.before hds c hc).2 t ht
    simp; omega
  have h2 : (ds.flatMap Written.tokens).filter (startOf last ds ≤ ·.line) =
      ds.flatMap Written.tokens := by
    rw [List.filter_eq_self]
    intro t ht
    simpa using (h.append.tail_lines t ht).1
  simp only [readerOf, List.flatMap_append, List.filter_append, h1, h2, List.nil_append]

/-- After the line on which a declaration begins, only later ones begin. -/
theorem begins_after {pre ds : List Written} {d : Written} (h : Good last (pre ++ d :: ds)) {m : Nat}
    (hm : d.line < m) (hb : (readerOf last (pre ++ d :: ds)).begins m = true) :
    ∃ e ∈ ds, e.line = m := by
  simp only [readerOf, List.any_eq_true, decide_eq_true_eq] at hb
  obtain ⟨e, he, rfl⟩ := hb
  rcases List.mem_append.1 he with he | he
  · have h1 := (h.before (by simp) e he).1
    have h2 : startOf last (d :: ds) = d.start := rfl
    have := h.append.start_le
    omega
  · rcases List.mem_cons.1 he with rfl | he
    · omega
    · exact ⟨e, he, rfl⟩

theorem docs_written {pre ds : List Written} {e : Written} (h : Good last (pre ++ e :: ds)) :
    (readerOf last (pre ++ e :: ds)).docs e.line = e.start ∧
      (readerOf last (pre ++ e :: ds)).begins e.line = true := by
  have hn : pre.find? (·.line = e.line) = none := by
    rw [List.find?_eq_none]
    intro c hc
    have h1 := (h.before (by simp) c hc).1
    have h2 : startOf last (e :: ds) = e.start := rfl
    have := h.append.start_le
    simp; omega
  constructor
  · simp [readerOf, List.find?_append, hn]
  · simp [readerOf]

/-! ## A declaration and what its part swallows -/

theorem grammar_tokens {d : Written} {next : Nat} (hd : d.Good next) (rest : List Token) :
    grammar (d.tokens ++ rest) = scan 0 d.line (d.body ++ rest) := by
  obtain ⟨l, t, hb, _⟩ := hd.ends
  cases hb' : d.body with
  | nil => simp [hb'] at hb
  | cons u us => cases hdoc : d.doc <;> simp [Written.tokens, hdoc, hb', grammar]

theorem headLine_tokens (d : Written) (rest : List Token) :
    headLine (d.tokens ++ rest) = some d.line := by
  cases hdoc : d.doc <;> simp [headLine, Written.tokens, hdoc]

/-- A declaration alone parses, or its error is on one of its lines. -/
theorem closed_or {d : Written} {next : Nat} (hd : d.Good next) :
    (d.closed = true ∧ grammar d.tokens = none) ∨
      (d.closed = false ∧ ∃ l, grammar d.tokens = some l ∧ d.line ≤ l ∧ l < next) := by
  have hg := grammar_tokens hd []
  rw [List.append_nil, List.append_nil] at hg
  rw [hg]
  unfold Written.closed
  rcases scan_plain [] d.body 0 d.line hd.plain with ⟨t, ht, h1, h2⟩ | ⟨_, h2⟩
  · rw [List.append_nil] at h1
    rw [h1]
    exact .inr ⟨rfl, _, rfl, hd.lines t ht⟩
  · rw [h2]
    simp only [scan]
    split
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨rfl, _, rfl, ?_⟩
      obtain ⟨l, t, hb, _⟩ := hd.ends
      have := hd.lines t (by rw [hb]; simp)
      simpa [hb] using this

/-- What a declaration with a bracket open swallows of those after it: more than the first line
of the next, up to a later one. -/
theorem swallows {e : Written} {es : List Written} (h : Good last (e :: es)) {k : Nat}
    (hk : k ≠ 0) :
    ∃ t r, (cut k true ((e :: es).flatMap Written.tokens)).1 = t :: r ∧ t.cuts = true ∧
      t.line = e.start ∧
      ∀ p ∈ (cut k true ((e :: es).flatMap Written.tokens)).2, ∃ u q, p = u :: q ∧ e.line < u.line := by
  have hlater : ∀ s, ∀ p ∈ (cut k s (e.body ++ es.flatMap Written.tokens)).2,
      ∃ u q, p = u :: q ∧ e.line < u.line := by
    intro s p hp
    obtain ⟨u, q, rfl, hu⟩ := cut_starts _ _ _ p hp
    refine ⟨u, q, rfl, ?_⟩
    have hmem : u ∈ e.body ++ es.flatMap Written.tokens := by
      rw [← cut_flatten (e.body ++ es.flatMap Written.tokens) k s]
      exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, hp, List.mem_cons_self⟩)
    rcases List.mem_append.1 hmem with hm | hm
    · rw [h.1.plain u hm] at hu; cases hu
    · have h1 := (h.2.tail_lines u hm).1
      have h2 := h.start_le
      omega
  cases hdoc : e.doc with
  | none =>
    refine ⟨⟨.begins, e.line, true, ()⟩, (cut k false (e.body ++ es.flatMap Written.tokens)).1, ?_,
      rfl, by simp [Written.start, hdoc], ?_⟩
    · simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_none, List.nil_append,
        List.cons_append, cut, Token.depth, hk, Bool.true_and, decide_false, Bool.false_and,
        Bool.false_eq_true, ite_false, reduceCtorEq]
    · simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_none, List.nil_append,
        List.cons_append, cut, Token.depth, hk, Bool.true_and, decide_false, Bool.false_and,
        Bool.false_eq_true, ite_false, reduceCtorEq]
      exact hlater _
  | some l =>
    refine ⟨⟨.doc, l, true, ()⟩, ⟨.begins, e.line, true, ()⟩ ::
      (cut k false (e.body ++ es.flatMap Written.tokens)).1, ?_, rfl,
      by simp [Written.start, hdoc], ?_⟩
    · simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_some, List.nil_append,
        List.cons_append, cut, Token.depth, hk, Bool.true_and, decide_false, Bool.false_and,
        Bool.false_eq_true, ite_false, reduceCtorEq]
    · simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_some, List.nil_append,
        List.cons_append, cut, Token.depth, hk, Bool.true_and, decide_false, Bool.false_and,
        Bool.false_eq_true, ite_false, reduceCtorEq]
      exact hlater _

/-! ## The first line that begins a declaration -/

theorem find_range {f : Nat → Bool} {m : Nat} : ∀ n a, a ≤ m → m < a + n → f m = true →
    (∀ l, a ≤ l → l < m → f l = false) → (List.range' a n).find? f = some m
  | 0, a, h1, h2, _, _ => by omega
  | n + 1, a, h1, h2, hm, hf => by
    rw [List.range'_succ, List.find?_cons]
    by_cases ha : a = m
    · rw [ha, hm]
    · rw [hf a (Nat.le_refl _) (by omega)]
      exact find_range n (a + 1) (by omega) (by omega) hm fun l hl => hf l (by omega)

theorem find_none {f : Nat → Bool} {a n : Nat} (hf : ∀ l, a ≤ l → l < a + n → f l = false) :
    (List.range' a n).find? f = none := by
  rw [List.find?_eq_none]
  intro l hl
  rw [List.mem_range'_1] at hl
  simp [hf l hl.1 hl.2]

/-! ## The theorem -/

/-- What a part has of a declaration: its tokens, and whether it breaks. -/
def Part.view (p : Part) : List Token × Bool := (p.tokens, p.breaks.isSome)

/-- Reading from the start of the declarations `ds`: where it resumes is later, and what it
reads. -/
def ReadsAll (R : Reader) (n : Nat) (ds : List Written) : Prop :=
  (∀ m, (R.stretch n).2 = some m → n < m ∧ m ≤ R.last) ∧
    (R.read n).map Part.view = ds.map fun d => (d.tokens, !d.closed)

theorem read_stretch {R : Reader} {n : Nat} (h : ∀ m, (R.stretch n).2 = some m → n < m ∧ m ≤ R.last) :
    R.read n = (R.stretch n).1 ++ (R.stretch n).2.elim [] R.read := by
  rw [Reader.read]
  congr 1
  cases hs : (R.stretch n).2 with
  | none => rfl
  | some m => simp only [h m hs, and_self, dite_true, Option.elim_some]

theorem reads_all {pre ds : List Written} (h : Good last (pre ++ ds)) (hds : ds ≠ []) :
    ReadsAll (readerOf last (pre ++ ds)) (startOf last ds) ds := by
  induction ds generalizing pre with
  | nil => exact absurd rfl hds
  | cons d ds ih =>
    have hR : pre ++ d :: ds = (pre ++ [d]) ++ ds := by simp
    have hd := h.append.1
    have hln := h.append.start_le
    have hlex := lex_written h hds
    have hst : (readerOf last (pre ++ d :: ds)).stretch (startOf last (d :: ds)) =
        (readerOf last (pre ++ d :: ds)).step none (parts ((d :: ds).flatMap Written.tokens)) := by
      rw [Reader.stretch, hlex]
    rw [List.flatMap_cons, parts_written hd] at hst
    generalize hRe : readerOf last (pre ++ d :: ds) = R at *
    have hRp : R.parse = grammar := by rw [← hRe]; rfl
    have hRl : R.last = last := by rw [← hRe]; rfl
    -- No line up to the next declaration begins one.
    have quiet : ∀ m, d.line < m → m < startOf last ds → R.begins m = false := by
      intro m h1 h2
      cases hb : R.begins m with
      | false => rfl
      | true =>
        rw [← hRe] at hb
        obtain ⟨e, he, rfl⟩ := begins_after h h1 hb
        have := h.append.2.begin_lines e he
        omega
    by_cases hk : after 0 d.body = 0 ∨ ds = []
    · -- The part is the declaration.
      have hcut : cut (after 0 d.body) true (ds.flatMap Written.tokens) =
          ([], if ds = [] then [] else parts (ds.flatMap Written.tokens)) := by
        rcases hk with hk | rfl
        · rw [hk]; exact cut_next h.append.2
        · rfl
      rw [hcut, List.append_nil] at hst
      have hstop : R.stop (if ds = [] then [] else parts (ds.flatMap Written.tokens)) =
          startOf last ds := by
        cases ds with
        | nil => simp [Reader.stop, startOf, hRl]
        | cons e es =>
          obtain ⟨t, ts, he, _, hl⟩ := e.tokens_cons
          simp [Reader.stop, parts, he, cut, startOf, hl]
      -- What the rest of the step is.
      have hrest : ∃ v : Part, v.view = (d.tokens, !d.closed) ∧ R.stretch (startOf last (d :: ds)) =
          (v :: (R.step none (if ds = [] then [] else parts (ds.flatMap Written.tokens))).1,
            (R.step none (if ds = [] then [] else parts (ds.flatMap Written.tokens))).2) := by
        rw [hst]
        rcases closed_or hd with ⟨hc, hg⟩ | ⟨hc, l, hg, hl1, hl2⟩
        · exact ⟨⟨d.tokens, none⟩, by simp [Part.view, hc],
            by simp only [Reader.step, Reader.breaks, hRp, hg, ite_self, Option.map_none]⟩
        · refine ⟨⟨d.tokens, some ⟨l, false⟩⟩, by simp [Part.view, hc], ?_⟩
          have hr : R.resumes d.tokens ⟨l, false⟩ (startOf last ds) = none := by
            have hh := headLine_tokens d []
            rw [List.append_nil] at hh
            refine find_none fun m h1 h2 => quiet m ?_ ?_
            · simp only [earliest, hh, Option.elim_some] at h1; omega
            · simp only [earliest, hh, Option.elim_some, Bool.false_eq_true, ite_false] at h1 h2
              omega
          simp only [Reader.step, Reader.breaks, hRp, hg, hstop, hr]
      obtain ⟨v, hv, hs⟩ := hrest
      cases hds' : ds with
      | nil =>
        subst hds'
        have h1 : ∀ m, (R.stretch (startOf last [d])).2 = some m →
            startOf last [d] < m ∧ m ≤ R.last := by
          intro m hm; rw [hs] at hm; simp [Reader.step] at hm
        refine ⟨h1, ?_⟩
        rw [read_stretch h1, hs]
        simp [Reader.step, hv]
      | cons e es =>
        have hne : ds ≠ [] := by simp [hds']
        have ih := ih (pre := pre ++ [d]) (hR ▸ h) hne
        rw [← hR, hRe] at ih
        have hlex' := lex_written (pre := pre ++ [d]) (hR ▸ h) hne
        rw [← hR, hRe] at hlex'
        have hs' : R.stretch (startOf last ds) = R.step none (parts (ds.flatMap Written.tokens)) := by
          rw [Reader.stretch, hlex']
        rw [ite_eq_right hne, ← hs'] at hs
        rw [← hds']
        have hlt : startOf last (d :: ds) < startOf last ds := by
          show d.start < _
          omega
        have h1 : ∀ m, (R.stretch (startOf last (d :: ds))).2 = some m →
            startOf last (d :: ds) < m ∧ m ≤ R.last := by
          intro m hm; rw [hs] at hm; have := ih.1 m hm; omega
        refine ⟨h1, ?_⟩
        rw [read_stretch h1, hs]
        have h2 := ih.2
        rw [read_stretch ih.1] at h2
        simp only [List.cons_append, List.map_cons, hv, h2]
    · -- A bracket is open, so the part goes on into the next declaration.
      have hk0 : after 0 d.body ≠ 0 := fun h => hk (.inl h)
      have hne : ds ≠ [] := fun h => hk (.inr h)
      cases hds' : ds with
      | nil => exact absurd hds' hne
      | cons e es =>
        subst hds'
        have ih := ih (pre := pre ++ [d]) (hR ▸ h) hne
        rw [← hR, hRe] at ih
        have he := h.append.2.start_le
        have hes : startOf last (e :: es) = e.start := rfl
        obtain ⟨t, r, hr1, htc, htl, hr2⟩ := swallows h.append.2 hk0
        -- The part breaks by the start of the next declaration.
        have hbr : d.closed = false ∧ ∃ l, grammar (d.tokens ++ t :: r) = some l ∧ l ≤ e.start := by
          rw [grammar_tokens hd]
          unfold Written.closed
          rcases scan_plain (t :: r) d.body 0 d.line hd.plain with ⟨u, hu, h1, h2⟩ | ⟨h1, h2⟩
          · have := (hd.lines u hu).2
            refine ⟨?_, u.line, h1, by omega⟩
            cases hsc : scan 0 d.line d.body with
            | none => rw [hsc] at h2; cases h2
            | some _ => rfl
          · rw [h1, h2]
            simp only [scan, htc, Bool.true_or, ite_true, hk0, ite_false]
            exact ⟨rfl, _, rfl, by omega⟩
        obtain ⟨hc, l, hg, hl⟩ := hbr
        have hdocs := docs_written (pre := pre ++ [d]) (hR ▸ h)
        rw [← hR, hRe] at hdocs
        have hstop : e.line < R.stop (cut (after 0 d.body) true ((e :: es).flatMap Written.tokens)).2 := by
          unfold Reader.stop
          cases hq : (cut (after 0 d.body) true ((e :: es).flatMap Written.tokens)).2 with
          | nil =>
            have := h.append.2.2.startOf_le
            simp [hRl]; omega
          | cons p ps =>
            obtain ⟨u, q, rfl, hu⟩ := hr2 p (by rw [hq]; exact List.mem_cons_self)
            simpa using hu
        have hres : R.resumes (d.tokens ++ t :: r) ⟨l, false⟩
            (R.stop (cut (after 0 d.body) true ((e :: es).flatMap Written.tokens)).2) = some e.line := by
          have hh := headLine_tokens d (t :: r)
          have ha : earliest (d.tokens ++ t :: r) ⟨l, false⟩ = max (d.line + 1) l := by
            simp [earliest, hh]
          rw [Reader.resumes, ha]
          refine find_range _ _ (by omega) (by omega) hdocs.2 fun m h1 h2 => ?_
          by_cases hm : m < startOf last (e :: es)
          · exact quiet m (by omega) hm
          · cases hb : R.begins m with
            | false => rfl
            | true =>
              rw [← hRe] at hb
              obtain ⟨f, hf, rfl⟩ := begins_after h (by omega) hb
              rcases List.mem_cons.1 hf with rfl | hf
              · omega
              · have := h.append.2.2.begin_lines f hf
                omega
        have hfil : (d.tokens ++ t :: r).filter (·.line < R.docs e.line) = d.tokens := by
          rw [hdocs.1, List.filter_append]
          have h1 : d.tokens.filter (·.line < e.start) = d.tokens := by
            rw [List.filter_eq_self]
            intro u hu
            have : u.line < startOf last (e :: es) := (h.append.token_lines u hu).2
            simp; omega
          have h2 : (t :: r).filter (·.line < e.start) = [] := by
            rw [List.filter_eq_nil_iff]
            intro u hu
            have hmem : u ∈ (e :: es).flatMap Written.tokens := by
              rw [← cut_flatten ((e :: es).flatMap Written.tokens) (after 0 d.body) true, hr1]
              exact List.mem_append_left _ hu
            have := (h.append.2.tail_lines u hmem).1
            simp; omega
          rw [h1, h2, List.append_nil]
        have hs : R.stretch (startOf last (d :: e :: es)) =
            ([⟨d.tokens, some ⟨l, false⟩⟩], some e.start) := by
          rw [hst, hr1]
          simp only [Reader.step, Reader.breaks, hRp, hg, hres, hfil]
          rw [hdocs.1]
        have hlast := h.append.2.2.startOf_le
        have h1 : ∀ m, (R.stretch (startOf last (d :: e :: es))).2 = some m →
            startOf last (d :: e :: es) < m ∧ m ≤ R.last := by
          intro m hm
          rw [hs] at hm
          cases hm
          rw [hRl]
          exact ⟨by show d.start < _; omega, by omega⟩
        refine ⟨h1, ?_⟩
        rw [read_stretch h1, hs]
        simp only [Option.elim_some, List.cons_append, List.nil_append, List.map_cons, Part.view, hc,
          Option.isSome_some, Bool.not_false]
        rw [← hes, ih.2, List.map_cons]

/-- **Each declaration with a bracket missing, or one too many, breaks one part, and the
declarations after it are read** (errors.resuming, errors.part-reports). Whatever the number of
declarations with such a mistake, reading the file from its start gives one part for each
declaration, with the declaration's own tokens, and the parts that break are those of the
declarations whose brackets don't balance.

Missing from errors.resuming: a file with a lexical error, and one whose last line isn't ended. The
grammar here is that of brackets, not the one of `Stilt.Grammar`. Of that one,
`Stilt.Grammar.breaks_at_next` proves that a `fn`, a `type`, a `const` or a `test` that leaves a
bracket open breaks by the second token of the next declaration. What is missing is the proof here
from that and `Reader.Laws`, in place of this grammar.

Missing from errors.part-reports: the same grammar, the errors of doc examples and properties, and
E0200, which is reported in a part with a syntax error. -/
theorem one_for_each {ds : List Written} (h : Good last ds) (hds : ds ≠ []) :
    ((readerOf last ds).read (startOf last ds)).map Part.view =
      ds.map fun d => (d.tokens, !d.closed) :=
  (reads_all (pre := []) h hds).2

/-! ## Examples -/

/-- `fn a() {`, whose `}` is left out, `/// doc` and `fn b() { }`, and `fn c() }`. -/
def leftOut : List Written :=
  [ ⟨none, 1, [⟨.opens, 1, false, ()⟩, ⟨.other, 2, false, ()⟩, ⟨.sep, 2, false, ()⟩]⟩,
    ⟨some 3, 4, [⟨.opens, 4, false, ()⟩, ⟨.closes, 5, false, ()⟩, ⟨.sep, 5, false, ()⟩]⟩,
    ⟨none, 6, [⟨.closes, 6, false, ()⟩, ⟨.sep, 6, false, ()⟩]⟩ ]

theorem leftOut_good : Good 6 leftOut := by
  refine ⟨⟨?_, ?_, ?_, ⟨[_, _], _, rfl, rfl⟩, ?_⟩, ⟨?_, ?_, ?_, ⟨[_, _], _, rfl, rfl⟩, ?_⟩,
    ⟨?_, ?_, ?_, ⟨[_], _, rfl, rfl⟩, ?_⟩, trivial⟩ <;> decide

/-- Two of the three have a mistake, so two parts break, and the second declaration is read. -/
example : ((readerOf 6 leftOut).read 1).map (·.breaks.isSome) = [true, false, true] := by
  have h := congrArg (List.map Prod.snd) (one_for_each leftOut_good (by decide))
  simpa [Part.view, Function.comp_def, leftOut, Written.closed, scan, Token.cuts, Token.depth,
    startOf, Written.start] using h

end Stilt.Recovery
