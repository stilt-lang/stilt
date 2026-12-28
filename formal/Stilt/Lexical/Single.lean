import Stilt.Lexical.Comments
import Stilt.Lexical.Levels

/-!
# Whether a comment's text is a single token

`exempt` decides `Exempt`, the tokens of a comment that get no warning though they parse
(lexical.commented-out-code.single-token). A string literal that interpolates is one token when the
levels that its tokens open close only at its end, which `depth` counts.
-/

namespace Stilt.Lexical

/-! ## Balanced marks, by counting -/

/-- How many levels are open after some marks, when `d` are before them, unless a mark closes one
that isn't open. -/
def depth : (d : Nat) → List Mark → Option Nat
  | d, [] => some d
  | d, .opens _ :: ms => depth (d + 1) ms
  | 0, .closes :: _ => none
  | d + 1, .closes :: ms => depth d ms

theorem Balanced.depth_append {v : List Mark} (h : Balanced v) :
    ∀ d r, depth d (v ++ r) = depth d r := by
  induction h with
  | nil => intros; rfl
  | level _ _ hu hv =>
    intro d r
    simp only [List.cons_append, List.append_assoc, depth, hu, hv]

/-- Marks that close `d` levels more than they open, each after balanced marks. -/
def Closes : (d : Nat) → List Mark → Prop
  | 0, ms => Balanced ms
  | d + 1, ms => ∃ u r, Balanced u ∧ ms = u ++ .closes :: r ∧ Closes d r

theorem closes_of_depth {ms : List Mark} : ∀ {d : Nat}, depth d ms = some 0 → Closes d ms := by
  induction ms with
  | nil =>
    intro d h
    obtain rfl : d = 0 := by simpa [depth] using h
    exact .nil
  | cons m ms ih =>
    intro d h
    cases m with
    | opens b =>
      obtain ⟨u, r, hu, rfl, hr⟩ := ih (d := d + 1) (by simpa [depth] using h)
      cases d with
      | zero => exact .level hu hr
      | succ d =>
        obtain ⟨u', r', hu', rfl, hr'⟩ := hr
        exact ⟨.opens b :: u ++ .closes :: u', r', .level hu hu', by simp, hr'⟩
    | closes =>
      cases d with
      | zero => simp [depth] at h
      | succ d => exact ⟨[], ms, .nil, rfl, ih (by simpa [depth] using h)⟩

theorem balanced_iff {ms : List Mark} : Balanced ms ↔ depth 0 ms = some 0 :=
  ⟨fun h => by simpa [depth] using h.depth_append 0 [], closes_of_depth⟩

/-! ## One token -/

/-- Whether tokens are a string literal: the levels that they open close at the last, and at no
token before it. -/
def stringLiteral : List Tok → Bool
  | [.str _] => true
  | .strHead t :: ts =>
    (match ts.getLast? with | some (.strTail _) => true | _ => false)
      && depth 0 ((Tok.strHead t :: ts).flatMap Tok.marks) = some 0
      && (List.range ts.length).all fun n =>
        depth 0 ((Tok.strHead t :: ts.take n).flatMap Tok.marks) ≠ some 0
  | _ => false

theorem stringLiteral_iff {ts : List Tok} : stringLiteral ts ↔ StringLiteral ts := by
  constructor
  · intro h
    unfold stringLiteral at h
    split at h
    · exact .plain _
    · rename_i t ts
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨hl, hb⟩, hp⟩ := h
      split at hl
      · rename_i u hu
        obtain ⟨ts, rfl⟩ := List.getLast?_eq_some_iff.1 hu
        refine .interpolated (balanced_iff.2 hb) fun x y hx hxb => ?_
        subst hx
        refine hp x.length (by simp) ?_
        simpa using balanced_iff.1 hxb
      · cases hl
    · cases h
  · intro h
    cases h with
    | plain t => rfl
    | @interpolated t ts u hb hp =>
      simp only [stringLiteral, List.cons_append, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, ne_eq, decide_not, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨⟨by simp, balanced_iff.1 hb⟩, fun n hn hd => ?_⟩
      have hn : n ≤ ts.length := by simp at hn; omega
      refine hp (ts.take n) (ts.drop n) (List.take_append_drop n ts).symm (balanced_iff.2 ?_)
      rwa [List.take_append_of_le_length hn] at hd

/-- Whether tokens are one. -/
def oneToken : List Tok → Bool
  | [.strHead _] => false
  | [_] => true
  | ts => stringLiteral ts

theorem oneToken_iff {ts : List Tok} : oneToken ts ↔ OneToken ts := by
  constructor
  · intro h
    unfold oneToken at h
    split at h
    · cases h
    · rename_i t ht
      exact .token t fun s e => ht s (by rw [e])
    · exact .string (stringLiteral_iff.1 h)
  · intro h
    cases h with
    | token t ht => cases t <;> first | rfl | exact absurd rfl (ht _)
    | string h =>
      have := stringLiteral_iff.2 h
      unfold oneToken
      split
      · simp [stringLiteral] at this
      · rfl
      · exact this

/-! ## Signs and parentheses around it -/

/-- Whether tokens are some that `p` accepts, after any number of `-`. -/
def signed (p : List Tok → Bool) : List Tok → Bool
  | .punct .minus :: ts => p (.punct .minus :: ts) || signed p ts
  | ts => p ts

theorem signed_iff {p : List Tok → Bool} {ts : List Tok} :
    signed p ts ↔ ∃ n u, ts = List.replicate n (.punct .minus) ++ u ∧ p u := by
  constructor
  · intro h
    induction ts with
    | nil => exact ⟨0, [], rfl, h⟩
    | cons t ts ih =>
      unfold signed at h
      split at h
      · rename_i us he
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · exact ⟨0, _, rfl, h⟩
        · obtain ⟨n, u, rfl, hu⟩ := ih h
          exact ⟨n + 1, u, rfl, hu⟩
      · exact ⟨0, _, rfl, h⟩
  · rintro ⟨n, u, rfl, hu⟩
    induction n with
    | zero =>
      change signed p u = true
      unfold signed
      split
      · exact Bool.or_eq_true _ _ ▸ .inl hu
      · exact hu
    | succ n ih =>
      change (p _ || signed p (List.replicate n (.punct .minus) ++ u)) = true
      rw [ih, Bool.or_true]

def parens? : List Tok → Option (List Tok)
  | .punct .lparen :: ts => if ts.getLast? = some (.punct .rparen) then some ts.dropLast else none
  | _ => none

theorem parens?_eq {ts u : List Tok} :
    parens? ts = some u ↔ ts = .punct .lparen :: u ++ [.punct .rparen] := by
  unfold parens?
  split
  · rename_i ts
    constructor
    · intro h
      split at h
      · rename_i hl
        obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 hl
        simpa using h
      · cases h
    · intro h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      simp [h]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h _ e

/-- Whether tokens are one, inside at most one pair of parentheses, after any number of `-` before
the parentheses and inside them, or `()` after any number of `-`. -/
def exempt (ts : List Tok) : Bool :=
  signed (· = [.punct .lparen, .punct .rparen]) ts || signed oneToken ts
    || signed (fun u => (parens? u).any (signed oneToken)) ts

/-- `exempt` decides the exemption of a single token (lexical.commented-out-code.single-token). -/
theorem exempt_iff {ts : List Tok} : exempt ts ↔ Exempt ts := by
  simp only [exempt, Bool.or_eq_true, decide_eq_true_eq, signed_iff, Option.any_eq_true,
    parens?_eq, oneToken_iff]
  constructor
  · rintro ((⟨n, _, rfl, rfl⟩ | ⟨n, u, rfl, h⟩) | ⟨m, _, rfl, _, rfl, n, u, rfl, h⟩)
    · exact .empty n
    · exact .bare n h
    · simpa using Exempt.parens m n h
  · intro h
    cases h with
    | empty n => exact .inl (.inl ⟨n, _, rfl, rfl⟩)
    | bare n h => exact .inl (.inr ⟨n, _, rfl, h⟩)
    | parens m n h => exact .inr ⟨m, _, by simp, _, rfl, n, _, rfl, h⟩

end Stilt.Lexical
