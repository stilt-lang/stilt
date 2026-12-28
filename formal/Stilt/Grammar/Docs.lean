import Stilt.Grammar.Classes
import Stilt.Lexical.Comments

/-!
# Doc comments as tokens

The parser reads a run of `///` comments as one token, just before the first token of
the next line. `runs` cuts the comments of a file into runs, and `merge` puts each
among the tokens, where it stands in the file. A run that can't document anything has
a class that no production takes, so it is a syntax error where it begins.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- A doc comment where it stands, and what comes after its `///`. -/
structure DocComment where
  text : Text
  offset : Nat
  line : Nat
  deriving DecidableEq, Repr

/-- The doc comments among pieces that `offset` characters and `line` newlines come before. -/
def docComments : (offset line : Nat) → List Piece → List DocComment
  | _, _, [] => []
  | o, l, .token _ w :: ps => docComments (o + w.length) l ps
  | o, l, .newline :: ps => docComments (o + 1) (l + 1) ps
  | o, l, .blank _ :: ps => docComments (o + 1) l ps
  | o, l, .comment w :: ps =>
    match commentKind w with
    | (.doc, t) => ⟨t, o, l⟩ :: docComments (o + (w.length + 2)) l ps
    | _ => docComments (o + (w.length + 2)) l ps

/-- Whether a doc comment is alone on its line. -/
def alone (ts : List Placed) (d : DocComment) : Bool := ts.all (·.line ≠ d.line)

/-- Whether two doc comments are on consecutive lines, each alone on its line. -/
def joins (ts : List Placed) (d e : DocComment) : Bool :=
  alone ts d && alone ts e && e.line == d.line + 1

/-- The runs of a file's doc comments. One that shares its line with code is a run of its own. -/
def runs (ts : List Placed) : List DocComment → List (List DocComment)
  | [] => []
  | d :: ds =>
    match runs ts ds with
    | (e :: r) :: rs => if joins ts d e then (d :: e :: r) :: rs else [d] :: (e :: r) :: rs
    | rs => [d] :: rs

/-- Each comment that follows another in a run joins it. -/
inductive Run (ts : List Placed) : List DocComment → Prop where
  | one (d : DocComment) : Run ts [d]
  | more {d e : DocComment} {r : List DocComment} :
      joins ts d e → Run ts (e :: r) → Run ts (d :: e :: r)

/-- The runs hold every doc comment once, in order. -/
theorem runs_flatten (ts : List Placed) (ds : List DocComment) : (runs ts ds).flatten = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold runs
    split
    · rename_i e r rs h
      rw [h] at ih
      split <;> simp [← ih]
    · simp [ih]

theorem runs_ne_nil (ts : List Placed) (ds : List DocComment) : [] ∉ runs ts ds := by
  induction ds with
  | nil => simp [runs]
  | cons d ds ih =>
    unfold runs
    split
    · rename_i h
      rw [h] at ih
      split <;> simp_all
    · simp [ih]

/-- Each run holds the comments of consecutive lines, each alone on its line, and no two runs next
to each other could be one (syntax.doc-comment-runs). -/
theorem runs_spec (ts : List Placed) (ds : List DocComment) :
    (∀ r ∈ runs ts ds, Run ts r)
      ∧ ∀ a b r s, r ++ [a] ∈ runs ts ds → b :: s ∈ runs ts ds →
          (∃ x y, runs ts ds = x ++ (r ++ [a]) :: (b :: s) :: y) → joins ts a b = false := by
  induction ds with
  | nil => simp [runs]
  | cons d ds ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have maximal : ∀ a b r s x y, runs ts ds = x ++ (r ++ [a]) :: (b :: s) :: y →
        joins ts a b = false := by
      intro a b r s x y h
      exact h₂ a b r s (by simp [h]) (by simp [h]) ⟨x, y, h⟩
    unfold runs
    split
    · rename_i e r' rs h
      have he := h₁ _ (by rw [h]; exact List.mem_cons_self)
      split
      · rename_i hj
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact .more hj he
          · exact h₁ r (by rw [h]; exact List.mem_cons_of_mem _ hr)
        · rintro a b r s _ _ ⟨x, y, hx⟩
          cases x with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hx
            obtain ⟨hr, hrs⟩ := hx
            cases r with
            | nil => simp at hr
            | cons c r =>
              simp only [List.cons_append, List.cons.injEq] at hr
              exact maximal a b r s [] y (by rw [h, hr.2, hrs]; rfl)
          | cons c x =>
            simp only [List.cons_append, List.cons.injEq] at hx
            exact maximal a b r s ((e :: r') :: x) y (by rw [h, hx.2]; rfl)
      · rename_i hj
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact .one d
          · exact h₁ r (by rw [h]; exact hr)
        · rintro a b r s _ _ ⟨x, y, hx⟩
          cases x with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hx
            obtain ⟨hr, ⟨rfl, _⟩, _⟩ := hx
            cases r with
            | nil =>
              cases hr
              simpa using hj
            | cons c r => simp at hr
          | cons c x =>
            simp only [List.cons_append, List.cons.injEq] at hx
            exact maximal a b r s x y (by rw [h, hx.2])
    · rename_i hne
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact .one d
        · exact h₁ r hr
      · rintro a b r s _ _ ⟨x, y, hx⟩
        cases x with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hx
          exact absurd hx.2 (hne b s y)
        | cons c x =>
          simp only [List.cons_append, List.cons.injEq] at hx
          exact maximal a b r s x y hx.2

/-! ## A run among the tokens -/

/-- A `;` holds no code. -/
def holdsCode (ts : List Placed) (line : Nat) : Bool :=
  ts.any fun t => t.line == line && t.tok != .sep

/-- Whether a run is before a line with code. -/
def attached (ts : List Placed) (r : List DocComment) : Bool :=
  match r.getLast? with
  | none => false
  | some d => alone ts d && holdsCode ts (d.line + 1)

/-- The classes that begin a declaration. -/
def declares : List Class :=
  [.keyword .pub, .keyword .extern, .keyword .fn, .keyword .type, .keyword .trait, .keyword .const,
    .keyword .test, .keyword .syntax, .keyword .effect, .keyword .macro]

/-- What comes before the first `//~` of a text, if it holds one. -/
def beforeMark : Text → Option Text
  | '/' :: '/' :: '~' :: _ => some []
  | c :: w => (beforeMark w).map (c :: ·)
  | [] => none

/-- A comment's text up to any `//~`, and up to the spaces before it. -/
def unmarked (w : Text) : Text :=
  match beforeMark w with
  | none => w
  | some v => (v.reverse.dropWhile (· = ' ')).reverse

/-- A doc line's text: the comment's, without one leading space, and up to any `//~` and the spaces
before it (syntax.doc-comment-text). -/
def docText (w : Text) : Text :=
  unmarked (match w with
    | ' ' :: w => w
    | w => w)

/-- The token of a run, before the token of the class `next`. -/
def docToken (ts : List Placed) (r : List DocComment) (next : Option Class) : Seen where
  class_ := if attached ts r ∧ next.any (· ∈ declares) then .doc else .strayDoc
  tok := .sep
  offset := (r.head?.map (·.offset)).getD 0
  line := (r.head?.map (·.line)).getD 0
  docs := r.map (docText ·.text)

/-- Whether a run comes before a token. A newline becomes a terminator after the comment that ends
its line, though the terminator is placed at the token before it (lexical.terminator-insertion,
lexical.terminator-positions). No written token begins where that one ends. The end of the file comes
after every comment, though it is placed there too. -/
def precedes (ts : List Placed) (r : List DocComment) (u : Seen) : Bool :=
  u.class_ = .endOfFile || r.head?.any fun d =>
    d.offset < u.offset || (d.line == u.line && ts.all fun t => t.offset != u.offset)

/-- Puts each run before the first token that is after it. -/
def merge (ts : List Placed) : (fuel : Nat) → List (List DocComment) → List Seen → List Seen
  | 0, _, us => us
  | _ + 1, [], us => us
  | fuel + 1, r :: rs, [] => docToken ts r none :: merge ts fuel rs []
  | fuel + 1, r :: rs, u :: us =>
    if precedes ts r u then
      docToken ts r (if rs.head?.any (precedes ts · u) then none else some u.class_)
        :: merge ts fuel rs (u :: us)
    else u :: merge ts fuel (r :: rs) us

def isDoc (u : Seen) : Bool := u.class_ = .doc ∨ u.class_ = .strayDoc

theorem isDoc_docToken (ts : List Placed) (r : List DocComment) (c : Option Class) :
    isDoc (docToken ts r c) := by
  unfold isDoc docToken
  simp only
  split <;> simp

/-- Doc comments change no other token: without their tokens, the rest is what it was. -/
theorem merge_filter (ts : List Placed) {fuel : Nat} {rs : List (List DocComment)}
    {us : List Seen} (hu : ∀ u ∈ us, isDoc u = false) :
    (merge ts fuel rs us).filter (!isDoc ·) = us := by
  have all : ∀ {us : List Seen}, (∀ u ∈ us, isDoc u = false) → us.filter (!isDoc ·) = us := by
    intro us hu
    exact List.filter_eq_self.2 fun u h => by simp [hu u h]
  induction fuel generalizing rs us with
  | zero => exact all hu
  | succ fuel ih =>
    cases rs with
    | nil => exact all hu
    | cons r rs =>
      cases us with
      | nil => simp [merge, isDoc_docToken, ih]
      | cons u us =>
        simp only [merge]
        split
        · simp [isDoc_docToken, ih hu]
        · have := ih (rs := r :: rs) (us := us) fun v hv => hu v (List.mem_cons_of_mem _ hv)
          simp [hu u List.mem_cons_self, this]

/-- Every run becomes a token, in order, with the text of each of its comments. -/
theorem merge_docs (ts : List Placed) {fuel : Nat} {rs : List (List DocComment)}
    {us : List Seen} (hu : ∀ u ∈ us, isDoc u = false) (hf : rs.length + us.length ≤ fuel) :
    ((merge ts fuel rs us).filter isDoc).map (·.docs) = rs.map (·.map (docText ·.text)) := by
  induction fuel generalizing rs us with
  | zero =>
    obtain rfl : rs = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : us = [] := List.length_eq_zero_iff.1 (by omega)
    rfl
  | succ fuel ih =>
    cases rs with
    | nil =>
      have : us.filter isDoc = [] := List.filter_eq_nil_iff.2 fun u h => by simp [hu u h]
      simp [merge, this]
    | cons r rs =>
      cases us with
      | nil =>
        have := ih (rs := rs) (us := []) (by simp) (by simp at hf ⊢; omega)
        simp only [merge, List.filter_cons, isDoc_docToken, ite_true, List.map_cons, this]
        rfl
      | cons u us =>
        simp only [merge]
        split
        · have := ih (rs := rs) hu (by simp only [List.length_cons] at hf ⊢; omega)
          simp only [List.filter_cons, isDoc_docToken, ite_true, List.map_cons, this]
          rfl
        · have := ih (rs := r :: rs) (us := us) (fun v hv => hu v (List.mem_cons_of_mem _ hv))
            (by simp only [List.length_cons] at hf ⊢; omega)
          simp only [List.filter_cons, hu u List.mem_cons_self, Bool.false_eq_true, ite_false, this]

/-- The tokens of a text as the parser reads them, with its doc comments and its end. -/
def read (cs : Text) : List Seen :=
  let ts := before (lex cs).2 (placed cs)
  let ds := docComments 0 1 (lex cs).1
  let ds := match (lex cs).2 with
    | none => ds
    | some f => ds.filter (·.offset < f.offset)
  -- The end is after the last token written, a separator that the parser ignores included.
  let us := classify (endOfFile ts) (grammarTokens ts)
  let rs := runs ts ds
  merge ts (rs.length + us.length) rs us

end Stilt.Grammar
