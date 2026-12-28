import Stilt.Lexical.Faults
import Stilt.Lexical.Terminators
import Stilt.Lexical.Separators
import Stilt.Lexical.Nesting
import Stilt.Lexical.Source

/-!
# From a text to the tokens that the parser reads

`tokenize` puts the parts of the lexer together: the tokens of a text, how deep they
nest, the terminators that its newlines become, and the separators that are left.
-/

namespace Stilt.Lexical

/-- What a file is, once the lexer has read it. -/
inductive Outcome where
  /-- E0001: the file isn't lexed at all. -/
  | source (byte : Nat)
  /-- E0008, at a character: the file isn't parsed. -/
  | nesting (offset : Nat)
  /-- The tokens that the parser reads, and the first lexical error, after them. -/
  | tokens (ts : List Placed) (fault : Option Fault)
  deriving DecidableEq, Repr

/-- The tokens of a text up to its first lexical error, before the terminators. -/
def placed (cs : Text) : List Placed := place 0 1 (lex cs).1

/-- The tokens before a lexical error (syntax.lexical-errors). An error at the quote of a string
literal that its line leaves open comes before the tokens of the literal's interpolations. -/
def before (fault : Option Fault) (ts : List Placed) : List Placed :=
  match fault with
  | none => ts
  | some f => ts.filter (·.offset < f.offset)

/-- The tokens that the parser reads. -/
def grammarTokens (ts : List Placed) : List Placed := drop Placed.tok (insert ts)

def tokenize (cs : Text) : Outcome :=
  match tooDeep (before (lex cs).2 (placed cs)) with
  | some t => .nesting t.offset
  | none => .tokens (grammarTokens (before (lex cs).2 (placed cs))) (lex cs).2

/-- The lexer on a file's bytes. -/
def tokenizeFile (b : ByteArray) : Outcome :=
  match Source.read b with
  | .error i => .source i
  | .ok cs => tokenize cs

/-- `Reading cs ps e`: by the rules, the text `cs` is the pieces `ps` up to its first lexical error
`e`, or to its end when it has none. -/
def Reading (cs : Text) (ps : List Piece) : Option Fault → Prop
  | none => Lexes {} cs ps
  | some f => Fails {} cs ps f

theorem lex_eq {cs : Text} {ps : List Piece} {e : Option Fault} :
    lex cs = (ps, e) ↔ Reading cs ps e := by
  cases e with
  | none => exact lexes_iff
  | some f => exact fails_iff

/-- The tokens before an error are those that begin before its place. -/
theorem mem_before {e : Option Fault} {ts : List Placed} {t : Placed} :
    t ∈ before e ts ↔ t ∈ ts ∧ ∀ f, e = some f → t.offset < f.offset := by
  cases e <;> simp [before]

/-- **What it is to nest too deep** (lexical.nesting): among the tokens before the file's first
lexical error, in order, some token opens a level with 256 open, and none before it does. The error
is where that token begins (`tooDeep_token`). -/
theorem tokenize_eq_nesting {cs : Text} {ps : List Piece} {e : Option Fault} (h : Reading cs ps e)
    {o : Nat} : tokenize cs = .nesting o ↔ ∃ x t y, before e (place 0 1 ps) = x ++ t :: y
      ∧ Shallow (marks x) ∧ ¬ Shallow (marks (x ++ [t])) ∧ t.offset = o := by
  simp only [tokenize, placed, lex_eq.2 h]
  constructor
  · intro ht
    split at ht
    · rename_i t hd
      obtain ⟨x, y, hx, hs, hn⟩ := tooDeep_eq_some.1 hd
      exact ⟨x, t, y, hx, hs, hn, by simpa using ht⟩
    · cases ht
  · rintro ⟨x, t, y, hx, hs, hn, rfl⟩
    rw [tooDeep_eq_some.2 ⟨x, y, hx, hs, hn⟩]

/-- Any other file is parsed: the parser reads the tokens before the first lexical error
(syntax.lexical-errors). -/
theorem tokenize_eq_tokens {cs : Text} {ps : List Piece} {e e' : Option Fault}
    (h : Reading cs ps e) {ts : List Placed} : tokenize cs = .tokens ts e' ↔
      Shallow (marks (before e (place 0 1 ps))) ∧ ts = grammarTokens (before e (place 0 1 ps))
        ∧ e' = e := by
  simp only [tokenize, placed, lex_eq.2 h, ← tooDeep_eq_none]
  split
  · rename_i t hd
    simp [hd]
  · rename_i hd
    simp [hd, eq_comm]

/-- The place of the end of a file: just after its last token (lexical.terminator-positions). -/
def endOfFile (ts : List Placed) : Nat × Nat :=
  match ts.getLast? with
  | none => (0, 1)
  | some t => (t.stop, t.line)

/-- The tokens that the parser reads are those of the rules: with a terminator where
`Terminates` says, and without the separators that `Ignores` says. -/
theorem grammarTokens_eq (cs : Text) : ∃ out, Inserted [] (placed cs) out
    ∧ Ignored (out.map Placed.tok) ((grammarTokens (placed cs)).map Placed.tok)
    ∧ Settled ((grammarTokens (placed cs)).map Placed.tok) := by
  refine ⟨insert (placed cs), (insert_iff (place_isOrdered 0 1 _)).1 rfl, ?_⟩
  have h : (grammarTokens (placed cs)).map Placed.tok
      = drop id ((insert (placed cs)).map Placed.tok) := dropFrom_map _ _ _
  exact ignored_iff.2 h

/-- Every tool that follows the rules reads a file's text into the same tokens, whatever the order
in which it applies them: the lexer is fixed. -/
theorem tokens_unique {cs : Text} {ps : List Piece} {out : List Placed} {ts : List Tok}
    (hl : Lexes {} cs ps) (hi : Inserted [] (place 0 1 ps) out)
    (hd : Ignored (out.map Placed.tok) ts) (hs : Settled ts) :
    ts = (grammarTokens (placed cs)).map Placed.tok := by
  have hp : placed cs = place 0 1 ps := by
    unfold placed
    rw [lexes_iff.2 hl]
  rw [grammarTokens, drop, dropFrom_map, hp, (insert_iff (place_isOrdered 0 1 ps)).2 hi]
  exact ignored_iff.1 ⟨hd, hs⟩

/-- A text with no lexical error is read whole. -/
theorem tokenize_eq {cs : Text} {ps : List Piece} (h : Lexes {} cs ps)
    (hd : tooDeep (placed cs) = none) : tokenize cs = .tokens (grammarTokens (place 0 1 ps)) none := by
  have hb : before (lex cs).2 (placed cs) = placed cs := by rw [lexes_iff.2 h]; rfl
  simp only [tokenize, hb, hd]
  simp [placed, lexes_iff.2 h]

end Stilt.Lexical
