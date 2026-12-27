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
  match tooDeep (placed cs) with
  | some t => .nesting t.offset
  | none => .tokens (grammarTokens (before (lex cs).2 (placed cs))) (lex cs).2

/-- The lexer on a file's bytes. -/
def tokenizeFile (b : ByteArray) : Outcome :=
  match Source.read b with
  | .error i => .source i
  | .ok cs => tokenize cs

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
  simp only [tokenize, hd]
  simp [before, placed, lexes_iff.2 h]

end Stilt.Lexical
