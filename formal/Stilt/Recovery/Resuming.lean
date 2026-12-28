import Stilt.Recovery.Parts

/-!
# A bracket left out costs one diagnostic

What reading in parts is for. A file is a list of declarations, each beginning in the first
column of a line of its own (`Written`), and its parser looks at brackets and at the words that
begin a declaration: a part is one declaration, whose brackets are closed (`grammar`). Any
number of the declarations have brackets left out, or too many. `one_for_each`: reading the
file gives back the declarations, one part for each, and the parts that break are those of the
declarations with a mistake. So a `}` left out costs one diagnostic, and the declarations after
it are read (errors.resuming).
-/

namespace Stilt.Recovery

/-- A declaration: its doc comment, if it has one, the word that begins it, and the tokens after
it, up to the separator before the next. -/
structure Written where
  doc : Option Nat
  line : Nat
  body : List Token

/-- The tokens of a declaration. -/
def Written.tokens (d : Written) : List Token :=
  (d.doc.elim [] fun l => [⟨.doc, l, true, ()⟩]) ++ ⟨.begins, d.line, true, ()⟩ :: d.body

/-- The line on which a declaration starts, that of its doc comment included. -/
def Written.start (d : Written) : Nat := d.doc.getD d.line

/-- The words after which a declaration is good: no other word that begins one, no doc comment,
and a separator at the end, which the newline before the next declaration gives. Its brackets
may be closed or not. -/
structure Written.Good (d : Written) (next : Nat) : Prop where
  doc : ∀ l, d.doc = some l → l < d.line
  plain : ∀ t ∈ d.body, t.cuts = false
  lines : ∀ t ∈ d.body, d.line ≤ t.line ∧ t.line < next
  ends : ∃ l t, d.body = l ++ [t] ∧ t.kind = .sep
  next : d.line < next

/-- The line on which the first of the declarations starts, or the one after the last line. -/
def startOf (last : Nat) (ds : List Written) : Nat := (ds.head?.map Written.start).getD (last + 1)

/-- The declarations of a file of `last` lines, each on lines before the next. -/
def Good (last : Nat) : List Written → Prop
  | [] => True
  | d :: ds => d.Good (startOf last ds) ∧ Good last ds

/-- The grammar's errors, of brackets and of declarations: `n` brackets are open, and `l` is the
line of the token before. A word that begins a declaration has no place inside another, nor a
closing bracket without an open one, nor the end of the part inside brackets. -/
def scan (n l : Nat) : List Token → Option Nat
  | [] => if n = 0 then none else some l
  | t :: ts =>
    if t.cuts || (t.kind = .closes && n = 0) then some t.line else scan (t.depth n) t.line ts

/-- The parser of a part: one declaration, or none. -/
def grammar : List Token → Option Nat
  | [] => none
  | [t] => if t.kind = .begins then none else some t.line
  | t :: u :: ts =>
    if t.kind = .begins then scan 0 t.line (u :: ts)
    else if t.kind = .doc ∧ u.kind = .begins then scan 0 u.line ts
    else some t.line

/-- The reader of a file of `last` lines that holds the declarations `ds`. -/
def readerOf (last : Nat) (ds : List Written) : Reader where
  last := last
  lex n := ((ds.flatMap Written.tokens).filter (n ≤ ·.line), none)
  parse := grammar
  begins m := ds.any (·.line = m)
  docs m := ((ds.find? (·.line = m)).map Written.start).getD m

/-- Whether a declaration parses alone. -/
def Written.closed (d : Written) : Bool := (scan 0 d.line d.body).isNone

/-! ## Cutting the declarations -/

/-- How many brackets are open after the tokens. -/
def after (n : Nat) (ts : List Token) : Nat := ts.foldl (fun n t => t.depth n) n

/-- Nothing cuts inside a declaration. -/
theorem cut_plain (rest : List Token) : ∀ (ts : List Token) n s, (∀ t ∈ ts, t.cuts = false) →
    cut n s (ts ++ rest) =
      let r := cut (after n ts) (ts.getLast?.elim s (·.kind = .sep)) rest
      (ts ++ r.1, r.2)
  | [], n, s, _ => rfl
  | t :: ts, n, s, h => by
    have ht := h t List.mem_cons_self
    have ih := cut_plain rest ts (t.depth n) (t.kind = .sep)
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, cut, ht, Bool.and_false, Bool.false_eq_true, ite_false, ih, after,
      List.foldl_cons]
    cases ts with
    | nil => rfl
    | cons u us => simp [List.getLast?_cons]

theorem scan_plain (rest : List Token) : ∀ (ts : List Token) n l, (∀ t ∈ ts, t.cuts = false) →
    (∃ t ∈ ts, scan n l (ts ++ rest) = some t.line ∧ (scan n l ts).isSome) ∨
      (scan n l (ts ++ rest) = scan (after n ts) (ts.getLast?.elim l Token.line) rest ∧
        scan n l ts = scan (after n ts) (ts.getLast?.elim l Token.line) [])
  | [], _, _, _ => .inr ⟨rfl, rfl⟩
  | t :: ts, n, l, h => by
    have ht := h t List.mem_cons_self
    simp only [List.cons_append, scan, ht, Bool.false_or]
    split
    · exact .inl ⟨t, List.mem_cons_self, rfl, rfl⟩
    · rcases scan_plain rest ts (t.depth n) t.line fun u hu => h u (List.mem_cons_of_mem _ hu) with
        ⟨u, hu, h1⟩ | h1
      · exact .inl ⟨u, List.mem_cons_of_mem _ hu, h1⟩
      · refine .inr ?_
        cases ts with
        | nil => exact h1
        | cons u us =>
          simp only [List.getLast?_cons, Option.elim_some] at h1 ⊢
          exact h1

theorem Written.tokens_cons (d : Written) : ∃ t ts, d.tokens = t :: ts ∧ t.cuts = true ∧
    t.line = d.start := by
  cases h : d.doc with
  | none => exact ⟨⟨.begins, d.line, true, ()⟩, d.body, by simp [Written.tokens, h], rfl,
      by simp [Written.start, h]⟩
  | some l => exact ⟨⟨.doc, l, true, ()⟩, ⟨.begins, d.line, true, ()⟩ :: d.body,
      by simp [Written.tokens, h], rfl, by simp [Written.start, h]⟩

/-- Cutting from the start of a declaration: its first part holds the declaration, and what
follows it up to where its brackets close. -/
theorem parts_written {d : Written} {next : Nat} (hd : d.Good next) (rest : List Token) :
    parts (d.tokens ++ rest) =
      (d.tokens ++ (cut (after 0 d.body) true rest).1) :: (cut (after 0 d.body) true rest).2 := by
  obtain ⟨l, t, hb, ht⟩ := hd.ends
  have hs : (d.body.getLast?.elim false fun x => decide (x.kind = .sep)) = true := by
    simp [hb, ht]
  have h := cut_plain rest d.body 0 false hd.plain
  rw [hs] at h
  cases hdoc : d.doc with
  | none => simp [parts, Written.tokens, hdoc, cut, Token.cuts, Token.depth, h]
  | some l => simp [parts, Written.tokens, hdoc, cut, Token.cuts, Token.depth, h]

/-- After a declaration whose brackets are closed, the next begins a part. -/
theorem cut_next {last : Nat} {ds : List Written} (h : Good last ds) :
    cut 0 true (ds.flatMap Written.tokens) =
      ([], if ds = [] then [] else parts (ds.flatMap Written.tokens)) := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    obtain ⟨t, ts, hd, hc, _⟩ := d.tokens_cons
    simp only [List.flatMap_cons, hd, List.cons_append, cut, hc, parts, reduceCtorEq, ite_false]
    simp

/-! ## Reading them -/

/-- Lines of a good file. -/
theorem Good.start_le {last : Nat} {d : Written} {ds : List Written} (h : Good last (d :: ds)) :
    d.start ≤ d.line ∧ d.line < startOf last ds := by
  refine ⟨?_, h.1.next⟩
  unfold Written.start
  cases hd : d.doc with
  | none => simp
  | some l => have := h.1.doc l hd; simp; omega

theorem Good.startOf_le {last : Nat} : ∀ {ds : List Written}, Good last ds → startOf last ds ≤ last + 1
  | [], _ => by simp [startOf]
  | d :: ds, h => by
    have h1 := h.start_le
    have h2 := h.2.startOf_le
    show d.start ≤ last + 1
    omega

/-- Every token of a declaration is between its start and the next declaration's. -/
theorem Good.token_lines {last : Nat} {d : Written} {ds : List Written} (h : Good last (d :: ds)) :
    ∀ t ∈ d.tokens, d.start ≤ t.line ∧ t.line < startOf last ds := by
  intro t ht
  have h1 := h.start_le
  have h2 := h.1.lines
  cases hd : d.doc with
  | none =>
    simp only [Written.tokens, hd, Option.elim_none, List.nil_append, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨h1.1, h1.2⟩
    · have := h2 t ht; omega
  | some l =>
    have hs : d.start = l := by simp [Written.start, hd]
    simp only [Written.tokens, hd, Option.elim_some, List.cons_append, List.nil_append,
      List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · simp only; omega
    · exact ⟨h1.1, h1.2⟩
    · have := h2 t ht; omega

theorem Good.tail_lines {last : Nat} : ∀ {ds : List Written}, Good last ds →
    ∀ t ∈ ds.flatMap Written.tokens, startOf last ds ≤ t.line ∧ t.line ≤ last
  | [], _, t, ht => by simp at ht
  | d :: ds, h, t, ht => by
    have hs : startOf last (d :: ds) = d.start := rfl
    have hl := h.2.startOf_le
    have hn := h.start_le
    rw [hs]
    rcases List.mem_append.1 (List.flatMap_cons ▸ ht) with ht | ht
    · have := h.token_lines t ht; omega
    · have := h.2.tail_lines t ht; omega

/-- The lines on which declarations begin, from one on. -/
theorem Good.begin_lines {last : Nat} : ∀ {ds : List Written}, Good last ds →
    ∀ e ∈ ds, startOf last ds ≤ e.line
  | d :: ds, h, e, he => by
    have h1 := h.start_le
    rcases List.mem_cons.1 he with rfl | he
    · exact h1.1
    · have := h.2.begin_lines e he
      show d.start ≤ _
      omega

end Stilt.Recovery
