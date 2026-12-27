import Stilt.Lexical.Stream

/-!
# Comments

A comment is a doc comment, a test annotation or an ordinary comment, by what comes
after its `//`. An ordinary comment that holds code gets a warning, unless its text
is a single token, which `Single` defines.
-/

namespace Stilt.Lexical

/-- What a comment is for. -/
inductive CommentKind where
  | doc | annotation | ordinary
  deriving DecidableEq, Repr

/-- The kind of a comment, and its text, given what comes after its `//`. -/
def commentKind : Text → CommentKind × Text
  | '/' :: w => (.doc, w)
  | '~' :: w => (.annotation, w)
  | w => (.ordinary, w)

/-- `////` starts a doc comment whose text begins with `/` (lexical.doc-comments), and `//~` an
annotation, not a doc comment (lexical.annotations). `/*` is two tokens
(lexical.no-block-comments). -/
example : (lex (text% "//// a")).1.map (fun | .comment w => some (commentKind w) | _ => none)
      = [some (.doc, text% "/ a")]
    ∧ (lex (text% "//~ E0100")).1.map (fun | .comment w => some (commentKind w) | _ => none)
      = [some (.annotation, text% " E0100")]
    ∧ tokens (lex (text% "/* a */")).1
      = [.punct .slash, .punct .star, .lower ['a'], .punct .star, .punct .slash] := by
  decide +kernel

/-! ## Text that is a single token -/

/-- The tokens of a string literal, which counts as one token even when it interpolates. -/
inductive StringLiteral : List Tok → Prop where
  | plain (t : Text) : StringLiteral [.str t]
  | interpolated {t : Text} {ts : List Tok} {u : Text} :
      Balanced ((Tok.strHead t :: ts ++ [Tok.strTail u]).flatMap Tok.marks) →
      (∀ x y, ts = x ++ y → ¬ Balanced ((Tok.strHead t :: x).flatMap Tok.marks)) →
      StringLiteral (Tok.strHead t :: ts ++ [Tok.strTail u])

/-- The tokens of a comment that are one token. A written `;` counts. -/
inductive OneToken : List Tok → Prop where
  | token (t : Tok) : (∀ s, t ≠ .strHead s) → OneToken [t]
  | string {ts : List Tok} : StringLiteral ts → OneToken ts

/-- The tokens of a comment that are exempt from the warning: one token, after an optional `-`,
inside an optional pair of parentheses, or both, in either order, or `()`
(lexical.commented-out-code.single-token). -/
inductive Exempt : List Tok → Prop where
  | empty : Exempt [.punct .lparen, .punct .rparen]
  | bare {ts : List Tok} : OneToken ts → Exempt ts
  | minus {ts : List Tok} : OneToken ts → Exempt (.punct .minus :: ts)
  | parens {ts : List Tok} : OneToken ts → Exempt (.punct .lparen :: ts ++ [.punct .rparen])
  | minusParens {ts : List Tok} : OneToken ts →
      Exempt (.punct .minus :: .punct .lparen :: ts ++ [.punct .rparen])
  | parensMinus {ts : List Tok} : OneToken ts →
      Exempt (.punct .lparen :: .punct .minus :: ts ++ [.punct .rparen])

end Stilt.Lexical
