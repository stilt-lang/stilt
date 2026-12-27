import Stilt.Lexical.Chars

/-!
# Operators and punctuation

The tokens of lexical.tokens, read by maximal munch.
-/

namespace Stilt.Lexical

/-- An operator or punctuation token. -/
inductive Punct where
  | plus | minus | star | slash | percent
  | plusWrap | minusWrap | starWrap
  | eqEq | bangEq | lt | le | gt | ge
  | ampAmp | pipePipe | bang
  | amp | pipe | caret | shl | shr
  | eq | plusEq | minusEq | starEq | slashEq | percentEq | plusWrapEq | minusWrapEq | starWrapEq
  | ampEq | pipeEq | caretEq | shlEq | shrEq
  | arrow | fatArrow
  | dot | dotDot | dotDotEq
  | comma | colon | semi
  | lparen | rparen | lbracket | rbracket | lbrace | rbrace
  | question | dollar | atSign | tick | hash
  deriving DecidableEq, Repr, Inhabited

namespace Punct

/-- How a token is written. -/
def text : Punct → Text
  | plus => text% "+" | minus => text% "-" | star => text% "*" | slash => text% "/"
  | percent => text% "%" | plusWrap => text% "+%" | minusWrap => text% "-%"
  | starWrap => text% "*%" | eqEq => text% "==" | bangEq => text% "!=" | lt => text% "<"
  | le => text% "<=" | gt => text% ">" | ge => text% ">=" | ampAmp => text% "&&"
  | pipePipe => text% "||" | bang => text% "!" | amp => text% "&" | pipe => text% "|"
  | caret => text% "^" | shl => text% "<<" | shr => text% ">>" | eq => text% "="
  | plusEq => text% "+=" | minusEq => text% "-=" | starEq => text% "*=" | slashEq => text% "/="
  | percentEq => text% "%=" | plusWrapEq => text% "+%=" | minusWrapEq => text% "-%="
  | starWrapEq => text% "*%=" | ampEq => text% "&=" | pipeEq => text% "|=" | caretEq => text% "^="
  | shlEq => text% "<<=" | shrEq => text% ">>=" | arrow => text% "->" | fatArrow => text% "=>"
  | dot => text% "." | dotDot => text% ".." | dotDotEq => text% "..=" | comma => text% ","
  | colon => text% ":" | semi => text% ";" | lparen => text% "(" | rparen => text% ")"
  | lbracket => text% "[" | rbracket => text% "]" | lbrace => text% "{" | rbrace => text% "}"
  | question => text% "?" | dollar => text% "$" | atSign => text% "@" | tick => text% "'"
  | hash => text% "#"

/-- Every token, the longer ones first. -/
def all : List Punct :=
  [plusWrapEq, minusWrapEq, starWrapEq, shlEq, shrEq, dotDotEq,
    plusWrap, minusWrap, starWrap, eqEq, bangEq, le, ge, ampAmp, pipePipe, shl, shr, plusEq,
    minusEq, starEq, slashEq, percentEq, ampEq, pipeEq, caretEq, arrow, fatArrow, dotDot,
    plus, minus, star, slash, percent, lt, gt, bang, amp, pipe, caret, eq, dot, comma, colon, semi,
    lparen, rparen, lbracket, rbracket, lbrace, rbrace, question, dollar, atSign, tick, hash]

theorem mem_all (p : Punct) : p ∈ all := by cases p <;> decide

/-- No two tokens are written alike. -/
theorem text_injective {p q : Punct} (h : p.text = q.text) : p = q := by
  have key : ∀ p ∈ all, ∀ q ∈ all, p.text = q.text → p = q := by decide +kernel
  exact key p (mem_all p) q (mem_all q) h

theorem text_ne_nil (p : Punct) : p.text ≠ [] := by cases p <;> decide

/-- The token that a text begins with: the first of `all` that is a prefix of it. -/
def munch (cs : Text) : Option Punct := all.find? (·.text.isPrefixOf cs)

/-- In `all`, a token comes before every shorter one. -/
theorem longest_first :
    all.Pairwise (fun p q => q.text.length ≤ p.text.length) := by decide +kernel

/-- `p` is the longest token that begins `cs`. -/
def Longest (p : Punct) (cs : Text) : Prop :=
  p.text <+: cs ∧ ∀ q : Punct, q.text <+: cs → q.text.length ≤ p.text.length

/-- Operators and punctuation are lexed by maximal munch: the lexer reads `p` exactly when `p`
begins the text and no longer token does (lexical.tokens). -/
theorem munch_eq_some {cs : Text} {p : Punct} : munch cs = some p ↔ Longest p cs := by
  constructor
  · intro h
    obtain ⟨hp, pre, post, hall, hpre⟩ := List.find?_eq_some_iff_append.1 h
    refine ⟨by simpa using hp, fun q hq => ?_⟩
    have hm := mem_all q
    have hs := longest_first
    rw [hall] at hm hs
    rcases List.mem_append.1 hm with hm | hm
    · have := hpre q hm
      simp [List.isPrefixOf_iff_prefix.2 hq] at this
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 q hm
  · intro ⟨hp, hmax⟩
    cases h : munch cs with
    | none =>
      have := List.find?_eq_none.1 h p (mem_all p)
      simp [List.isPrefixOf_iff_prefix.2 hp] at this
    | some q =>
      obtain ⟨hq, pre, post, hall, hpre⟩ := List.find?_eq_some_iff_append.1 h
      have hq : q.text <+: cs := by simpa using hq
      have h₁ := hmax q hq
      have h₂ : p.text.length ≤ q.text.length := by
        have hm := mem_all p
        have hs := longest_first
        rw [hall] at hm hs
        rcases List.mem_append.1 hm with hm | hm
        · have := hpre p hm
          simp [List.isPrefixOf_iff_prefix.2 hp] at this
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 p hm
      rw [text_injective ((List.prefix_of_prefix_length_le hq hp h₁).eq_of_length
        (Nat.le_antisymm h₁ h₂))]

/-- A text begins with no token exactly when `munch` finds none. -/
theorem munch_eq_none {cs : Text} : munch cs = none ↔ ∀ p : Punct, ¬ p.text <+: cs := by
  simp only [munch, List.find?_eq_none, List.isPrefixOf_iff_prefix]
  exact ⟨fun h p => h p (mem_all p), fun h p _ => h p⟩

/-- Whether a token opens a bracket. -/
def opens : Punct → Bool
  | lparen | lbracket | lbrace => true
  | _ => false

/-- Whether a token closes a bracket. -/
def closes : Punct → Bool
  | rparen | rbracket | rbrace => true
  | _ => false

/-- `..=`, `+%=` and `>>=` are each one token, and `?.` is two: a hole and the token after it, as
in `?..` and `?..=` (lexical.tokens). -/
example : munch (text% "..=3") = some dotDotEq ∧ munch (text% "+%=1") = some plusWrapEq
    ∧ munch (text% ">>=1") = some shrEq ∧ munch (text% "?.x") = some question
    ∧ munch (text% "?..=x") = some question := by decide

end Punct

end Stilt.Lexical
