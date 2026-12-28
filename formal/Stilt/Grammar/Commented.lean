import Stilt.Grammar.Parser
import Stilt.Lexical.Single

/-!
# Commented-out code

A `//` comment that holds code gets the warning W0001. `IsCode` is the rule: the comment's text
has a tree of the grammar, as statements or as items, and isn't exempt. `isCode` is the parser's
answer, and `isCode_iff` says that they agree.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The tokens of a comment's text between the braces of a block. The text is on one line, and a
newline ends it, so that a comment in it doesn't hold the brace. -/
def inBraces (w : Text) : List Seen := (read ('{' :: w ++ ['\n', '}'])).dropLast

/-- The tokens of a comment's text, when no lexical error ends it, it has more than separators, and
it isn't exempt. -/
def Counts (w : Text) : Prop :=
  (lex w).2 = none ∧ 1 < (read w).length ∧ ¬ Exempt (tokens (lex w).1)

/-- A comment's text that is code: one or more complete statements, or one or more items
(lexical.commented-out-code). -/
def IsCode (w : Text) : Prop :=
  Counts w ∧ ((∃ f, IsTree .block (inBraces w) f ∧ Settled .block f)
    ∨ (read w).head?.map (·.class_) ≠ some (.keyword .module)
      ∧ ∃ f, IsTree .file (read w) f ∧ Settled .file f)

def isTree : Grammar.Answer Term Name Seen → Bool
  | .tree _ => true
  | .error _ => false

def isCode (w : Text) : Bool :=
  (lex w).2.isNone && 1 < (read w).length && !exempt (tokens (lex w).1)
    && (isTree (parseTokens .block (inBraces w))
      || (read w).head?.map (·.class_) ≠ some (.keyword .module)
        && isTree (parseTokens .file (read w)))

theorem isTree_iff {n : Name} {us : List Seen} :
    isTree (parseTokens n us) ↔ ∃ f, IsTree n us f ∧ Settled n f := by
  constructor
  · intro h
    cases he : parseTokens n us with
    | tree f => exact ⟨f, parseAs_eq_tree.1 (parseTokens_eq_tree.1 he)⟩
    | error _ => rw [he] at h; cases h
  · rintro ⟨f, h⟩
    rw [parseTokens_eq_tree.2 (parseAs_eq_tree.2 h)]
    rfl

/-- The parser finds the code of comments exactly. -/
theorem isCode_iff {w : Text} : isCode w ↔ IsCode w := by
  simp only [isCode, IsCode, Counts, Bool.and_eq_true, Bool.or_eq_true, isTree_iff,
    decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true', ← exempt_iff,
    Bool.not_eq_true, and_assoc]

/-- The comments that get W0001, each with how many characters come before it. Doc comments and
annotations are no `//` comments in this sense. -/
def codeComments : (offset : Nat) → List Piece → List Nat
  | _, [] => []
  | o, .comment w :: ps =>
    (if (commentKind w).1 = .ordinary && isCode w then [o] else [])
      ++ codeComments (o + (w.length + 2)) ps
  | o, p :: ps => codeComments (o + p.text.length) ps

/-- **The comments that hold code are the ordinary ones whose text parses.** A comment gets W0001
exactly when it is neither a doc comment nor an annotation, and its text is complete statements or
items that aren't a single token (lexical.commented-out-code, lexical.annotations). -/
theorem codeComments_iff {ps : List Piece} : ∀ {o i : Nat}, i ∈ codeComments o ps ↔
    ∃ a w b, ps = a ++ .comment w :: b ∧ i = o + (a.flatMap Piece.text).length
      ∧ (commentKind w).1 = .ordinary ∧ IsCode w := by
  induction ps with
  | nil => simp [codeComments]
  | cons p ps ih =>
    intro o i
    have later (n : Nat) (hn : n = p.text.length) : i ∈ codeComments (o + n) ps ↔
        ∃ a w b, p :: ps = p :: a ++ .comment w :: b
          ∧ i = o + ((p :: a).flatMap Piece.text).length
          ∧ (commentKind w).1 = .ordinary ∧ IsCode w := by
      rw [ih]
      simp only [List.cons_append, List.cons.injEq, true_and, List.flatMap_cons,
        List.length_append, hn, Nat.add_assoc]
    have split : (∃ a w b, p :: ps = a ++ .comment w :: b
        ∧ i = o + (a.flatMap Piece.text).length ∧ (commentKind w).1 = .ordinary ∧ IsCode w)
        ↔ (∃ w, p = .comment w ∧ i = o ∧ (commentKind w).1 = .ordinary ∧ IsCode w)
          ∨ ∃ a w b, p :: ps = p :: a ++ .comment w :: b
            ∧ i = o + ((p :: a).flatMap Piece.text).length
            ∧ (commentKind w).1 = .ordinary ∧ IsCode w := by
      constructor
      · rintro ⟨a, w, b, hp, hi⟩
        cases a with
        | nil => exact .inl ⟨w, by simpa using (List.cons.inj hp).1, by simpa using hi⟩
        | cons q a =>
          obtain rfl : p = q := (List.cons.inj hp).1
          exact .inr ⟨a, w, b, hp, hi⟩
      · rintro (⟨w, rfl, hi⟩ | ⟨a, w, b, hp, hi⟩)
        · exact ⟨[], w, ps, rfl, by simpa using hi⟩
        · exact ⟨p :: a, w, b, hp, hi⟩
    rw [split]
    cases p with
    | comment w =>
      rw [codeComments, List.mem_append, later (w.length + 2) rfl]
      refine or_congr ?_ Iff.rfl
      simp only [Piece.comment.injEq, exists_eq_left', ← isCode_iff]
      by_cases h : (commentKind w).1 = .ordinary ∧ isCode w = true
      · simp [h]
      · rw [ite_eq_right (by simpa using h)]
        simp only [List.not_mem_nil, false_iff]
        exact fun h' => h h'.2
    | blank | newline | token =>
      rw [codeComments, later _ rfl]
      · simp
      · simp

/-- The Reference's own examples: the comments that get the warning, and those that get none
(lexical.commented-out-code, lexical.commented-out-code.single-token). -/
theorem comment_examples :
    ([text% " print(\"debug: {total}\")", text% " pub fn f() {}", text% " var n = 0",
        text% " f(x)", text% " i.e. done", text% " x;", text% " ;x", text% " ((1))",
        text% " (-(1))"].all isCode)
      ∧ ([text% " see f(x)", text% " TODO(ana): tidy up", text% " fallthrough", text% " 42",
        text% " -1", text% " (unused)", text% " (-1)", text% " -(1)", text% " --1",
        text% " -(-1)", text% " \"done\"",
        text% " ?", text% " ;", text% " \"a {f(x)} b\"", text% " ()", text% ""].all
          (!isCode ·)) := by decide +kernel

end Stilt.Grammar
