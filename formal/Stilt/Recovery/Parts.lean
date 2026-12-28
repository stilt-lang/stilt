/-!
# Reading a file in parts

A file with a syntax error is read a part at a time: its tokens are cut into parts, each part
is parsed alone, and reading resumes at the declaration after one that breaks. The module takes
the lexer and the parser of a part as given (`Reader`), with what it needs of them stated
(`Reader.Laws`), and proves what the reading makes of them:

* cutting loses no token, and a part cut again is itself (`parts_flatten`, `parts_again`);
* each time reading resumes, it is at a later line, so it ends (`resumes_later`), and the guard
  that Lean needs to see that never stops it (`read_eq`).

`Stilt.Recovery.Resuming` proves what the rules are for: each declaration with a bracket
missing costs one diagnostic, and the others are read as in a file without mistakes.
-/

namespace Stilt.Recovery

/-- What cutting a file sees of a token. -/
inductive Kind where
  | sep
  | opens
  | closes
  | doc
  /-- A word that begins a declaration of Stilt, `meta` before `use` included. -/
  | begins
  /-- A word that begins a declaration of another language, with what must follow it. -/
  | foreign
  | other
  deriving DecidableEq, Repr

/-- A token: its kind, its line, whether it starts in the first column, and what a parser reads
of it, which cutting doesn't look at. -/
structure Token (α : Type := Unit) where
  kind : Kind
  line : Nat
  first : Bool := false
  val : α
  deriving DecidableEq, Repr

variable {α : Type}

/-- Whether a part may start at the token. -/
def Token.cuts (t : Token α) : Bool :=
  t.kind = .doc || t.kind = .begins || t.kind = .foreign

/-- How many brackets are open after a token. A closing bracket closes the innermost open one,
whatever its kind, and none when none is open. -/
def Token.depth (t : Token α) (n : Nat) : Nat :=
  match t.kind with
  | .opens => n + 1
  | .closes => n - 1
  | _ => n

/-! ## Cutting -/

/-- Cuts tokens, of which `n` brackets are open before the first and `s` says whether a
separator comes before it: the rest of the part they start in, and the parts after it. -/
def cut (n : Nat) (s : Bool) : List (Token α) → List (Token α) × List (List (Token α))
  | [] => ([], [])
  | t :: ts =>
    let r := cut (t.depth n) (t.kind = .sep) ts
    if s && n = 0 && t.cuts then ([], (t :: r.1) :: r.2) else (t :: r.1, r.2)

/-- The parts of a file's tokens (errors.parts). A file without a token is one part without
one.

Missing from errors.parts: which words begin a part. A token of the model says whether it does,
and its text and its lexing are left out. -/
def parts (ts : List (Token α)) : List (List (Token α)) := (cut 0 false ts).1 :: (cut 0 false ts).2

theorem cut_flatten (ts : List (Token α)) :
    ∀ n s, (cut n s ts).1 ++ (cut n s ts).2.flatten = ts := by
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro n s
    simp only [cut]
    split
    · simpa using ih _ _
    · simpa using ih _ _

/-- **Cutting loses no token, and gives none to two parts** (errors.parts). -/
theorem parts_flatten (ts : List (Token α)) : (parts ts).flatten = ts := by
  simpa [parts] using cut_flatten ts 0 false

theorem cut_starts (ts : List (Token α)) : ∀ n s, ∀ p ∈ (cut n s ts).2,
    ∃ t p', p = t :: p' ∧ t.cuts = true := by
  induction ts with
  | nil => intro _ _ p hp; simp [cut] at hp
  | cons t ts ih =>
    intro n s p hp
    simp only [cut] at hp
    split at hp
    · rename_i h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨t, _, rfl, by simp only [Bool.and_eq_true] at h; exact h.2⟩
      · exact ih _ _ p hp
    · exact ih _ _ p hp

/-- Cut again, the rest of a part is itself. -/
theorem cut_first (ts : List (Token α)) : ∀ n s, cut n s (cut n s ts).1 = ((cut n s ts).1, []) := by
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro n s
    simp only [cut]
    split
    · rfl
    · rename_i h
      simp only [cut, ih, h, Bool.false_eq_true, ite_false]

theorem cut_later (ts : List (Token α)) : ∀ n s, ∀ p ∈ (cut n s ts).2, cut 0 false p = (p, []) := by
  induction ts with
  | nil => intro _ _ p hp; simp [cut] at hp
  | cons t ts ih =>
    intro n s p hp
    simp only [cut] at hp
    split at hp
    · rename_i h
      rcases List.mem_cons.1 hp with rfl | hp
      · have hn : n = 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
        subst hn
        simp [cut, cut_first]
      · exact ih _ _ p hp
    · exact ih _ _ p hp

/-- **A part is a file of its own** (errors.parts): cut again, it is one part. -/
theorem parts_again {ts p : List (Token α)} (h : p ∈ parts ts) : parts p = [p] := by
  have : cut 0 false p = (p, []) := by
    rcases List.mem_cons.1 h with rfl | h
    · exact cut_first ts 0 false
    · exact cut_later ts 0 false p h
  simp [parts, this]

theorem mem_of_mem_parts {ts p : List (Token α)} (h : p ∈ parts ts) {t : Token α} (ht : t ∈ p) :
    t ∈ ts := by
  rw [← parts_flatten ts]; exact List.mem_flatten.2 ⟨p, h, ht⟩

/-! ## Reading -/

/-- Where a part breaks: its line, and whether it is at the lexical error that ends it. -/
structure Breaks where
  line : Nat
  lexical : Bool
  deriving DecidableEq, Repr

/-- A lexer and the parser of a part, for one text. -/
structure Reader (α : Type := Unit) where
  /-- The number of the text's last line. -/
  last : Nat
  /-- The tokens of the text from a line on, up to its first lexical error, and the line of
  that error. -/
  lex : Nat → List (Token α) × Option Nat
  /-- The line of the grammar error of a part, if it has one. -/
  parse : List (Token α) → Option Nat
  /-- Whether a line starts in its first column with a word that begins a declaration of
  Stilt. -/
  begins : Nat → Bool
  /-- The line of the first doc comment of the declaration on a line, or that line. -/
  docs : Nat → Nat

/-- Where a part breaks (errors.breaks): at its grammar error, or at the lexical error that ends
it when the parser accepts every token before it.

Missing from errors.breaks: the doc examples and the properties that don't parse, which break no
part. -/
def Reader.breaks (R : Reader α) (p : List (Token α)) (fault : Option Nat) : Option Breaks :=
  match R.parse p with
  | some l => some ⟨l, false⟩
  | none => fault.map (⟨·, true⟩)

/-- The line of a part's first token after its doc comments, or of its first token when it
holds nothing else. -/
def headLine (p : List (Token α)) : Option Nat :=
  match p.find? (·.kind ≠ .doc) with
  | some t => some t.line
  | none => p.head?.map Token.line

/-- The first line at which reading may resume after a part that breaks at `b`. -/
def earliest (p : List (Token α)) (b : Breaks) : Nat :=
  max ((headLine p).elim 0 (· + 1)) (if b.lexical then b.line + 1 else b.line)

/-- The line of the declaration at which reading resumes (errors.resuming): the first that
begins with a word of Stilt in its first column, no earlier than the part's error and after its
own first line, and before the next part, which starts on the line `stop`. -/
def Reader.resumes (R : Reader α) (p : List (Token α)) (b : Breaks) (stop : Nat) : Option Nat :=
  (List.range' (earliest p b) (stop - earliest p b)).find? R.begins

/-- A part as it is read: its tokens, and where it breaks. -/
structure Part (α : Type := Unit) where
  tokens : List (Token α)
  breaks : Option Breaks
  deriving DecidableEq, Repr

/-- What reading needs of a lexer and of a text. -/
structure Reader.Laws (R : Reader α) : Prop where
  /-- A file without a token has no grammar error. -/
  empty : R.parse [] = none
  /-- The tokens from a line on are on lines from that one to the last. -/
  tokens : ∀ n, ∀ t ∈ (R.lex n).1, n ≤ t.line ∧ t.line ≤ R.last
  /-- So is the lexical error. -/
  fault : ∀ n l, (R.lex n).2 = some l → n ≤ l
  /-- The doc comments of a declaration are above it, and nothing else is between them: they are
  after the line on which an earlier part starts, and after an earlier lexical error. -/
  docs : ∀ m, R.docs m ≤ m
  docsAfterHead : ∀ n, ∀ p ∈ parts (R.lex n).1, ∀ l, headLine p = some l → ∀ m, l < m →
    R.begins m = true → l < R.docs m
  docsAfterFault : ∀ n l, (R.lex n).2 = some l → ∀ m, l < m → R.begins m = true → l < R.docs m

/-- The line on which the part after the first of `ps` starts, or the line after the last. -/
def Reader.stop (R : Reader α) (ps : List (List (Token α))) : Nat :=
  (ps.head?.bind (·.head?)).elim (R.last + 1) Token.line

/-- Reads the parts of one lexing, up to where reading resumes. A part that ends early has the
tokens of the lines before that one. -/
def Reader.step (R : Reader α) (fault : Option Nat) :
    List (List (Token α)) → List (Part α) × Option Nat
  | [] => ([], none)
  | p :: ps =>
    match R.breaks p (if ps = [] then fault else none) with
    | none => (⟨p, none⟩ :: (R.step fault ps).1, (R.step fault ps).2)
    | some b =>
      match R.resumes p b (R.stop ps) with
      | some m => ([⟨p.filter (·.line < R.docs m), some b⟩], some (R.docs m))
      | none => (⟨p, some b⟩ :: (R.step fault ps).1, (R.step fault ps).2)

/-- The parts read from the line `n` in one go, and the line where reading resumes. -/
def Reader.stretch (R : Reader α) (n : Nat) : List (Part α) × Option Nat :=
  R.step (R.lex n).2 (parts (R.lex n).1)

/-- The parts of the text from the line `n` on. Lean must see that reading ends, so it stops
when it would resume no later than it started; `read_eq` says that this never happens. -/
def Reader.read (R : Reader α) (n : Nat) : List (Part α) :=
  (R.stretch n).1 ++
    match (R.stretch n).2 with
    | none => []
    | some m => if _ : n < m ∧ m ≤ R.last then R.read m else []
termination_by R.last - n

theorem resumes_spec {R : Reader α} {p : List (Token α)} {b : Breaks} {stop m : Nat}
    (h : R.resumes p b stop = some m) : earliest p b ≤ m ∧ m < stop ∧ R.begins m = true := by
  have hm := List.mem_of_find?_eq_some h
  rw [List.mem_range'_1] at hm
  exact ⟨hm.1, by omega, List.find?_some h⟩

/-- **Reading resumes at the first line that meets the conditions** (errors.resuming): no line
before it does. -/
theorem resumes_first {R : Reader α} {p : List (Token α)} {b : Breaks} {stop m : Nat}
    (h : R.resumes p b stop = some m) : ∀ l, earliest p b ≤ l → l < m → R.begins l = false := by
  intro l hl hlm
  obtain ⟨_, hms, _⟩ := resumes_spec h
  obtain ⟨as, bs, he, hf⟩ := List.find?_eq_some_iff_append.1 h |>.2
  have hmem : l ∈ List.range' (earliest p b) (stop - earliest p b) := by
    rw [List.mem_range'_1]; omega
  rw [he] at hmem
  rcases List.mem_append.1 hmem with h1 | h1
  · simpa using hf l h1
  · have hp := List.pairwise_lt_range' (s := earliest p b) (n := stop - earliest p b)
    rw [he, List.pairwise_append] at hp
    rcases List.mem_cons.1 h1 with rfl | h1
    · omega
    · have := List.rel_of_pairwise_cons hp.2.1 h1; omega

/-- What makes a step end early. -/
theorem step_resumes {R : Reader α} {fault : Option Nat} {m : Nat} :
    ∀ {ps : List (List (Token α))}, (R.step fault ps).2 = some m →
      ∃ l r p b m', ps = l ++ p :: r ∧ R.breaks p (if r = [] then fault else none) = some b ∧
        R.resumes p b (R.stop r) = some m' ∧ m = R.docs m'
  | [], h => by simp [Reader.step] at h
  | p :: ps, h => by
    simp only [Reader.step] at h
    split at h
    · obtain ⟨l, r, q, b, m', rfl, h'⟩ := step_resumes h
      exact ⟨p :: l, r, q, b, m', rfl, h'⟩
    · rename_i b hb
      split at h
      · rename_i m' hm
        exact ⟨[], ps, p, b, m', rfl, hb, hm, (Option.some.inj h).symm⟩
      · obtain ⟨l, r, q, b, m', rfl, h'⟩ := step_resumes h
        exact ⟨p :: l, r, q, b, m', rfl, h'⟩

/-- **Reading ends** (errors.resuming): each time it resumes, it is at a later line of the
file. -/
theorem resumes_later {R : Reader α} (L : R.Laws) {n m : Nat} (h : (R.stretch n).2 = some m) :
    n < m ∧ m ≤ R.last := by
  obtain ⟨l, r, p, b, m', hs, hb, hr, rfl⟩ := step_resumes h
  obtain ⟨h1, h2, h3⟩ := resumes_spec hr
  have hp : p ∈ parts (R.lex n).1 := hs ▸ List.mem_append_right _ List.mem_cons_self
  have hstop : R.stop r ≤ R.last + 1 := by
    unfold Reader.stop
    cases hr : r.head?.bind (·.head?) with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      obtain ⟨q, hq, ht⟩ := Option.bind_eq_some_iff.1 hr
      have hq : q ∈ parts (R.lex n).1 := hs ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_of_mem_head? hq))
      have := (L.tokens n t (mem_of_mem_parts hq (List.mem_of_mem_head? ht))).2
      omega
  refine ⟨?_, Nat.le_trans (L.docs m') (by omega)⟩
  unfold earliest at h1
  cases hh : headLine p with
  | some l =>
    have hl : l < R.docs m' := L.docsAfterHead n p hp l hh m' (by
      rw [hh] at h1; simp only [Option.elim_some] at h1; omega) h3
    have : n ≤ l := by
      unfold headLine at hh
      split at hh
      · rename_i t ht
        cases hh
        exact (L.tokens n t (mem_of_mem_parts hp (List.mem_of_find?_eq_some ht))).1
      · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hh
        exact (L.tokens n t (mem_of_mem_parts hp (List.mem_of_mem_head? ht))).1
    omega
  | none =>
    -- A part without a token breaks only at the lexical error that ends it.
    have hp0 : p = [] := by
      unfold headLine at hh
      split at hh
      · simp at hh
      · cases p with
        | nil => rfl
        | cons _ _ => simp at hh
    subst hp0
    rw [hh] at h1
    simp only [Reader.breaks, L.empty, Option.map_eq_some_iff] at hb
    obtain ⟨f, hf, rfl⟩ := hb
    have hf : (R.lex n).2 = some f := by
      split at hf
      · exact hf
      · simp at hf
    simp only [Option.elim_none, ite_true] at h1
    have h4 := L.docsAfterFault n f hf m' (by omega) h3
    have h5 := L.fault n f hf
    omega

/-- What is read from a line on: the parts of one go, and those from the line where reading
resumes. -/
theorem read_eq {R : Reader α} (L : R.Laws) (n : Nat) :
    R.read n = (R.stretch n).1 ++ (R.stretch n).2.elim [] R.read := by
  rw [Reader.read]
  congr 1
  cases h : (R.stretch n).2 with
  | none => rfl
  | some m => simp only [resumes_later L h, and_self, dite_true, Option.elim_some]

/-- A file without a syntax error is read whole: each part is one that the cut gives, and none
breaks. -/
theorem read_clean {R : Reader α} (L : R.Laws) {n : Nat} (hf : (R.lex n).2 = none)
    (hp : ∀ p ∈ parts (R.lex n).1, R.parse p = none) :
    R.read n = (parts (R.lex n).1).map (⟨·, none⟩) := by
  have : ∀ ps : List (List (Token α)), (∀ p ∈ ps, R.parse p = none) →
      R.step none ps = (ps.map (⟨·, none⟩), none) := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro h
      have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp [Reader.step, Reader.breaks, h p List.mem_cons_self, ih]
  rw [read_eq L, Reader.stretch, hf, this _ hp]; simp

end Stilt.Recovery
