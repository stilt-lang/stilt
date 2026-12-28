import Stilt.Lexical.Levels

/-!
# How deep brackets nest

A file whose brackets and interpolations open more than 256 levels is E0008. The
check reads the tokens in order, and stops at the first that opens a level with 256
already open.
-/

namespace Stilt.Lexical

/-- How many levels can be open (lexical.nesting). -/
def maxLevels : Nat := 256

/-- Whether a mark opens a level with `maxLevels` already open. -/
def overflowsAt (bs : List Bracket) : Mark → Bool
  | .opens _ => decide (maxLevels ≤ bs.length)
  | .closes => false

/-- Whether one of the marks opens a level with `maxLevels` already open. -/
def overflows : List Bracket → List Mark → Bool
  | _, [] => false
  | bs, m :: ms => overflowsAt bs m || overflows (step bs m) ms

/-- The first token that opens a level with `maxLevels` already open. -/
def tooDeepFrom : List Bracket → List Placed → Option Placed
  | _, [] => none
  | bs, t :: ts =>
    if overflows bs t.tok.marks then some t else tooDeepFrom (t.tok.marks.foldl step bs) ts

/-- The first token of a file that nests too deep. -/
def tooDeep (ts : List Placed) : Option Placed := tooDeepFrom [] ts

/-- The marks `ms` never have more than `maxLevels` levels open. -/
def Shallow (ms : List Mark) : Prop :=
  ∀ u v bs, ms = u ++ v → Opened u bs → bs.length ≤ maxLevels

theorem shallow_iff {ms : List Mark} :
    Shallow ms ↔ ∀ u v, ms = u ++ v → (levels u).length ≤ maxLevels :=
  ⟨fun h u v e => h u v _ e (opened_levels u), fun h u v _ e ho => ho.levels_eq ▸ h u v e⟩

theorem Shallow.left {u v : List Mark} (h : Shallow (u ++ v)) : Shallow u :=
  fun x y bs e ho => h x (y ++ v) bs (by rw [e, List.append_assoc]) ho

theorem overflows_iff {ms : List Mark} : ∀ {u : List Mark}, Shallow u →
    (overflows (levels u) ms = false ↔ Shallow (u ++ ms)) := by
  induction ms with
  | nil => intro u hu; simp [overflows, hu]
  | cons m ms ih =>
    intro u hu
    have hstep : step (levels u) m = levels (u ++ [m]) := by simp [levels_append]
    have hsnoc : Shallow (u ++ [m]) ↔ (levels (u ++ [m])).length ≤ maxLevels := by
      rw [shallow_iff]
      constructor
      · exact fun h => h _ [] (by simp)
      · intro h x y e
        rcases List.append_eq_append_iff.1 e with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
        · cases z with
          | nil => rw [hz, List.append_nil]; exact shallow_iff.1 hu u [] (by simp)
          | cons c z =>
            simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at hz'
            rw [hz, ← hz'.1, hz'.2.1]
            exact h
        · exact shallow_iff.1 hu x z hz
    have hhead : overflowsAt (levels u) m = false ↔ Shallow (u ++ [m]) := by
      rw [hsnoc, levels_append]
      cases m with
      | opens b => simp [overflowsAt, step]; omega
      | closes =>
        have := shallow_iff.1 hu u [] (by simp)
        simp only [overflowsAt, List.foldl_cons, List.foldl_nil, step, List.length_tail, true_iff]
        omega
    simp only [overflows, Bool.or_eq_false_iff, hhead, hstep]
    constructor
    · rintro ⟨h₁, h₂⟩
      simpa using (ih h₁).1 h₂
    · intro h
      have h : Shallow ((u ++ [m]) ++ ms) := by simpa using h
      exact ⟨h.left, (ih h.left).2 h⟩

theorem levels_snoc (u : List Placed) (t : Placed) :
    t.tok.marks.foldl step (levels (marks u)) = levels (marks (u ++ [t])) := by
  rw [marks_append, levels_append]
  simp [marks]

theorem tooDeepFrom_spec {ts : List Placed} : ∀ {u : List Placed}, Shallow (marks u) →
    match tooDeepFrom (levels (marks u)) ts with
    | none => Shallow (marks (u ++ ts))
    | some t => ∃ x y, ts = x ++ t :: y ∧ Shallow (marks (u ++ x))
        ∧ ¬ Shallow (marks (u ++ x ++ [t])) := by
  induction ts with
  | nil => intro u hu; simpa [tooDeepFrom] using hu
  | cons t ts ih =>
    intro u hu
    have hm : marks (u ++ [t]) = marks u ++ t.tok.marks := by simp [marks]
    simp only [tooDeepFrom]
    by_cases ho : overflows (levels (marks u)) t.tok.marks
    · rw [ite_eq_left ho]
      refine ⟨[], ts, rfl, by simpa using hu, ?_⟩
      rw [List.append_nil, hm, ← overflows_iff hu]
      simp [ho]
    · rw [ite_eq_right ho, levels_snoc]
      have hs : Shallow (marks (u ++ [t])) := by
        rw [hm, ← overflows_iff hu]
        simpa using ho
      have := ih hs
      cases h : tooDeepFrom (levels (marks (u ++ [t]))) ts with
      | none =>
        rw [h] at this
        simpa using this
      | some t' =>
        rw [h] at this
        obtain ⟨x, y, rfl, hx, hx'⟩ := this
        exact ⟨t :: x, y, rfl, by simpa using hx, by simpa using hx'⟩

/-- A file nests too deep at the first token that opens a level with 256 already open, if there is
one (lexical.nesting). -/
theorem tooDeep_eq_some {ts : List Placed} {t : Placed} : tooDeep ts = some t ↔
    ∃ x y, ts = x ++ t :: y ∧ Shallow (marks x) ∧ ¬ Shallow (marks (x ++ [t])) := by
  have hnil : Shallow (marks []) := by
    rw [shallow_iff]
    intro u v h
    simp only [marks, List.flatMap_nil, List.nil_eq, List.append_eq_nil_iff] at h
    rw [h.1]
    decide
  have spec := tooDeepFrom_spec (ts := ts) hnil
  simp only [List.nil_append] at spec
  constructor
  · intro h
    unfold tooDeep at h
    rw [show tooDeepFrom (levels (marks [])) ts = some t from h] at spec
    exact spec
  · rintro ⟨x, y, hx, hs, hd⟩
    cases h : tooDeep ts with
    | none =>
      rw [show tooDeepFrom (levels (marks [])) ts = none from h] at spec
      refine absurd ?_ hd
      rw [hx, ← List.singleton_append, ← List.append_assoc, marks_append] at spec
      exact spec.left
    | some t' =>
      rw [show tooDeepFrom (levels (marks [])) ts = some t' from h] at spec
      obtain ⟨x', y', hx', hs', hd'⟩ := spec
      have shorter : ∀ {a b : List Placed} {s s' : Placed} {c d : List Placed},
          a ++ s :: c = b ++ s' :: d → Shallow (marks b) → ¬ Shallow (marks (a ++ [s])) →
          b.length ≤ a.length := by
        intro a b s s' c d e hb ha
        rcases Nat.lt_or_ge a.length b.length with hl | hl
        · exfalso
          apply ha
          rcases List.append_eq_append_iff.1 e with ⟨z, hz, hz'⟩ | ⟨z, hz, _⟩
          · cases z with
            | nil => rw [hz] at hl; simp at hl
            | cons w z =>
              simp only [List.cons_append, List.cons.injEq] at hz'
              rw [hz, ← hz'.1, ← List.singleton_append, ← List.append_assoc, marks_append] at hb
              exact hb.left
          · rw [hz] at hl; simp at hl; omega
        · exact hl
      rw [hx] at hx'
      have h₁ := shorter hx' hs' hd
      have h₂ := shorter hx'.symm hs hd'
      have := (List.append_inj hx' (by omega)).2
      simp only [List.cons.injEq] at this
      rw [this.1]

theorem tooDeep_eq_none {ts : List Placed} : tooDeep ts = none ↔ Shallow (marks ts) := by
  constructor
  · intro h
    have hnil : Shallow (marks []) := by
      rw [shallow_iff]
      intro u v h
      simp only [marks, List.flatMap_nil, List.nil_eq, List.append_eq_nil_iff] at h
      rw [h.1]
      decide
    have spec := tooDeepFrom_spec (ts := ts) hnil
    rw [show tooDeepFrom (levels (marks [])) ts = none from h] at spec
    exact spec
  · intro h
    cases ht : tooDeep ts with
    | none => rfl
    | some t =>
      obtain ⟨x, y, rfl, _, hd⟩ := tooDeep_eq_some.1 ht
      rw [← List.singleton_append, ← List.append_assoc, marks_append] at h
      exact absurd h.left hd

/-- The token where a file nests too deep is a bracket, or a string literal's text up to its first
interpolation. So the error is at the bracket or at the literal's `"`, where those tokens begin.
The text between two interpolations closes one level before it opens the next, so it never opens
too many. -/
theorem tooDeep_token {ts : List Placed} {t : Placed} (h : tooDeep ts = some t) :
    t.tok = .punct .lparen ∨ t.tok = .punct .lbracket ∨ t.tok = .punct .lbrace
      ∨ ∃ s, t.tok = .strHead s := by
  obtain ⟨x, y, rfl, hs, hd⟩ := tooDeep_eq_some.1 h
  rw [show marks (x ++ [t]) = marks x ++ t.tok.marks by simp [marks], ← overflows_iff hs] at hd
  have hlen := shallow_iff.1 hs (marks x) [] (by simp)
  cases ht : t.tok with
  | punct p => rw [ht] at hd; cases p <;> simp_all [Tok.marks, overflows, overflowsAt]
  | strHead s => exact .inr (.inr (.inr ⟨s, rfl⟩))
  | strMid s =>
    rw [ht] at hd
    simp only [Tok.marks, overflows, overflowsAt, step, List.length_tail, Bool.false_or, Bool.or_false,
      decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at hd
    have : maxLevels = 256 := rfl
    omega
  | _ => rw [ht] at hd; simp [Tok.marks, overflows, overflowsAt] at hd

/-- 256 levels are allowed, and one more is too many. -/
example : (tooDeep (List.replicate 256 ⟨.punct .lparen, 0, 1, 1⟩)).isNone
    ∧ (tooDeep (List.replicate 256 ⟨.punct .lparen, 0, 1, 1⟩ ++ [⟨.strHead [], 7, 2, 1⟩]))
      = some ⟨.strHead [], 7, 2, 1⟩
    ∧ (tooDeep ((List.replicate 300 [⟨.punct .lbrace, 0, 1, 1⟩, ⟨.punct .rbrace, 0, 1, 1⟩]).flatten))
      = none := by
  decide +kernel

end Stilt.Lexical
