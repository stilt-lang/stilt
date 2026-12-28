import Stilt.Lexical.Positions

/-!
# Brackets and the levels they open

Brackets and interpolations nest. The levels open after some tokens decide where a
newline ends a statement and when a file nests too deep. `Opened` says which levels
are open, by pairing each bracket with the one that closes it, and `levels` counts
them in one pass.
-/

namespace Stilt.Lexical

/-- What opens a level. -/
inductive Bracket where
  | paren | square | brace
  /-- The `{` that begins an interpolation. -/
  | interpolation
  deriving DecidableEq, Repr

/-- What a token does to the levels. -/
inductive Mark where
  | opens (b : Bracket)
  | closes
  deriving DecidableEq, Repr

/-- The marks of a token, in the order that it makes them: the text between two interpolations
ends one and begins the next. -/
def Tok.marks : Tok → List Mark
  | .punct .lparen => [.opens .paren]
  | .punct .lbracket => [.opens .square]
  | .punct .lbrace => [.opens .brace]
  | .punct .rparen | .punct .rbracket | .punct .rbrace => [.closes]
  | .strHead _ => [.opens .interpolation]
  | .strMid _ => [.closes, .opens .interpolation]
  | .strTail _ => [.closes]
  | _ => []

/-- The marks of some tokens. -/
def marks (ts : List Placed) : List Mark := ts.flatMap (·.tok.marks)

theorem marks_append (ts us : List Placed) : marks (ts ++ us) = marks ts ++ marks us := by
  simp [marks]

/-! ## The levels open -/

/-- Every level that the marks open, they close, and they close no other. -/
inductive Balanced : List Mark → Prop where
  | nil : Balanced []
  | level {b : Bracket} {u v : List Mark} : Balanced u → Balanced v →
      Balanced (.opens b :: u ++ .closes :: v)

/-- `Opened ms bs`: after the marks `ms`, the levels open are those of `bs`, the innermost
first. A closing mark closes the innermost level open, if one is (lexical.nesting). -/
inductive Opened : List Mark → List Bracket → Prop where
  | balanced {ms : List Mark} : Balanced ms → Opened ms []
  /-- With no level open, a closing mark closes none. -/
  | extra {ms v : List Mark} : Opened ms [] → Balanced v → Opened (ms ++ .closes :: v) []
  | level {ms v : List Mark} {b : Bracket} {bs : List Bracket} : Opened ms bs → Balanced v →
      Opened (ms ++ .opens b :: v) (b :: bs)

/-- The levels open after one more mark. -/
def step (bs : List Bracket) : Mark → List Bracket
  | .opens b => b :: bs
  | .closes => bs.tail

/-- The levels open after some marks, counted in one pass. -/
def levels (ms : List Mark) : List Bracket := ms.foldl step []

theorem Balanced.append {u v : List Mark} (hu : Balanced u) (hv : Balanced v) :
    Balanced (u ++ v) := by
  induction hu with
  | nil => exact hv
  | @level b _ _ hx _ _ ih =>
    have := Balanced.level (b := b) hx ih
    simpa using this

theorem Opened.append {ms v : List Mark} {bs : List Bracket} (h : Opened ms bs)
    (hv : Balanced v) : Opened (ms ++ v) bs := by
  cases h with
  | balanced h => exact .balanced (h.append hv)
  | extra h hw =>
    rw [List.append_assoc, List.cons_append]
    exact .extra h (hw.append hv)
  | level h hw =>
    rw [List.append_assoc, List.cons_append]
    exact .level h (hw.append hv)

theorem Opened.step {ms : List Mark} {bs : List Bracket} (h : Opened ms bs) (m : Mark) :
    Opened (ms ++ [m]) (step bs m) := by
  cases m with
  | opens b => exact .level h .nil
  | closes =>
    cases h with
    | balanced h => exact .extra (.balanced h) .nil
    | extra h hv => exact .extra (.extra h hv) .nil
    | @level ms v b bs h hv =>
      have := h.append (.level (b := b) hv .nil)
      simpa [Lexical.step] using this

/-- The levels that one pass counts are the ones that pairing the brackets leaves open. -/
theorem opened_levels (ms : List Mark) : Opened ms (levels ms) := by
  have key : ∀ (ms ds : List Mark) (bs : List Bracket), Opened ds bs →
      Opened (ds ++ ms) (ms.foldl step bs) := by
    intro ms
    induction ms with
    | nil => intro ds bs h; simpa using h
    | cons m ms ih =>
      intro ds bs h
      have := ih (ds ++ [m]) _ (h.step m)
      simpa using this
  exact key ms [] [] (.balanced .nil)

theorem Balanced.foldl {v : List Mark} (h : Balanced v) (bs : List Bracket) :
    v.foldl Lexical.step bs = bs := by
  induction h generalizing bs with
  | nil => rfl
  | level _ _ ihu ihv => simp [List.foldl_append, ihu, ihv, Lexical.step]

theorem Opened.levels_eq {ms : List Mark} {bs : List Bracket} (h : Opened ms bs) :
    levels ms = bs := by
  induction h with
  | balanced h => exact h.foldl []
  | extra _ hv ih =>
    unfold levels at *
    simp [List.foldl_append, ih, hv.foldl, Lexical.step]
  | level _ hv ih =>
    unfold levels at *
    simp [List.foldl_append, ih, hv.foldl, Lexical.step]

/-- The levels open after some marks are the ones that `levels` counts, and no others. -/
theorem opened_iff {ms : List Mark} {bs : List Bracket} : Opened ms bs ↔ levels ms = bs :=
  ⟨Opened.levels_eq, fun h => h ▸ opened_levels ms⟩

/-- The innermost level open is `b`: a mark opened it, and what follows closes every level that
it opens. -/
def Innermost (ms : List Mark) (b : Bracket) : Prop :=
  ∃ u v, ms = u ++ .opens b :: v ∧ Balanced v

theorem innermost_iff {ms : List Mark} {b : Bracket} :
    Innermost ms b ↔ (levels ms).head? = some b := by
  constructor
  · rintro ⟨u, v, rfl, hv⟩
    rw [(Opened.level (opened_levels u) hv).levels_eq]
    rfl
  · intro h
    have ho := opened_levels ms
    cases hl : levels ms with
    | nil => rw [hl] at h; cases h
    | cons c bs =>
      rw [hl] at h ho
      cases h
      cases ho with
      | level _ hv => exact ⟨_, _, rfl, hv⟩

theorem levels_append (u v : List Mark) : levels (u ++ v) = v.foldl step (levels u) :=
  List.foldl_append

end Stilt.Lexical
