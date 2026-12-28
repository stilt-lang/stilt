import Stilt.Grammar.Parts

/-!
# The syntax errors

`syntax_codes` says that every syntax error of a text is a lexical error or an error of the grammar
(errors.syntax-errors), and `syntax_listed` where the grammar puts each of those that the Reference
names.
-/

namespace Stilt.Grammar.Reports

open Stilt.Lexical Stilt.Recovery

/-- The codes of the lexical errors of a text, that of nesting too deep among them, and of the
grammar's. -/
def IsSyntaxCode (c : String) : Prop := c = "E0100" ∨ c = "E0008" ∨ ∃ k : ErrorKind, c = k.code

theorem lexicalErrors_codes {cs : Text} {e : Error} (h : e ∈ lexicalErrors cs) :
    IsSyntaxCode e.code := by
  unfold lexicalErrors at h
  split at h
  · cases h
  · obtain rfl := List.mem_singleton.1 h
    exact .inr (.inr ⟨_, rfl⟩)

theorem grammarErrors_codes {cs : Text} {a : Grammar.Answer Term Name Seen} {e : Error}
    (h : e ∈ grammarErrors cs a) : IsSyntaxCode e.code := by
  unfold grammarErrors at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain rfl := List.mem_singleton.1 h
        exact .inl rfl

theorem exampleErrors_codes {d : DocComment} {e : Error} (h : e ∈ exampleErrors d) :
    IsSyntaxCode e.code := by
  unfold exampleErrors at h
  split at h
  · cases h
  · split at h
    simp only at h
    obtain ⟨e', h₁, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 h₁ with h | h
    · exact (lexicalErrors_codes h : IsSyntaxCode e'.code)
    · exact (grammarErrors_codes h : IsSyntaxCode e'.code)

theorem breakError_codes {cs : Text} {p : Recovery.Part Word} {e : Error}
    (h : e ∈ breakError cs p) :
    IsSyntaxCode e.code := by
  unfold breakError at h
  split at h
  · cases h
  · simp only at h
    split at h
    · split at h
      · cases h
      · obtain rfl := List.mem_singleton.1 h
        exact .inr (.inr ⟨_, rfl⟩)
    · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact .inl rfl

/-- The first of some errors is one of them. -/
theorem earliest_mem (e : Error) (es : List Error) : earliest e es ∈ e :: es := by
  induction es generalizing e with
  | nil => exact List.mem_singleton_self e
  | cons e' es ih =>
    unfold earliest
    split
    · exact List.mem_cons_of_mem _ (ih e')
    · rcases List.mem_cons.1 (ih e) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem partErrors_codes {cs : Text} {e : Error} : ∀ {ps : List (Recovery.Part Word)},
    e ∈ partErrors cs ps → IsSyntaxCode e.code
  | [], h => by cases h
  | p :: ps, h => by
    have here : ∀ {es : List Error} {k : Error → Bool} {ds : List DocComment},
        es = breakError cs p ++ (ds.flatMap exampleErrors).filter k →
          ∀ e ∈ es, IsSyntaxCode e.code := by
      rintro _ k ds rfl e h
      rcases List.mem_append.1 h with h | h
      · exact breakError_codes h
      · obtain ⟨d, _, h⟩ := List.mem_flatMap.1 (List.mem_filter.1 h).1
        exact exampleErrors_codes h
    unfold partErrors at h
    simp only at h
    generalize hes : breakError cs p ++ List.filter _ _ = es at h
    cases es with
    | nil => exact partErrors_codes h
    | cons e' es =>
      rcases List.mem_cons.1 h with rfl | h
      · exact here hes.symm _ (earliest_mem _ _)
      · exact partErrors_codes h

/-- **The syntax errors of a text are its lexical errors and the errors of the grammar**
(errors.syntax-errors). -/
theorem syntax_codes {cs : Text} {e : Error} (h : e ∈ fileErrors cs) : IsSyntaxCode e.code := by
  unfold fileErrors at h
  split at h
  · obtain rfl := List.mem_singleton.1 h
    exact .inr (.inl rfl)
  · exact partErrors_codes h

/-- What the errors of the grammar include (errors.syntax-errors), each with the place where the
grammar puts it: a declared name of the wrong case, a keyword and a reserved word used as names, a
word after `without` that isn't a limit, a type alias, a row variable that a type declares, a bound
on a type's parameter, a misplaced doc comment, and an example that doesn't parse. A primitive type
name used as a name is none. -/
theorem syntax_listed :
    [text% "fn Name() {}", text% "type point = { x: i64 }", text% "fn while() {}",
        text% "fn async() {}", text% "fn f() without speed {}", text% "type A = B",
        text% "type A<e> = { x: i64 }", text% "type A<T: Show> = { x: T }",
        text% "fn f() {}\n/// A.", text% "/// ex: 1 +\nfn f() {}",
        text% "fn f() { let bool = 1 }"].map (fun cs => (fileErrors cs).map fun e =>
          (e.code, e.offset))
      = [[("E0100", 3)], [("E0100", 5)], [("E0100", 3)], [("E0100", 3)], [("E0100", 15)],
        [("E0100", 10)], [("E0100", 8)], [("E0100", 8)], [("E0100", 10)], [("E0100", 11)], []] := by
  decide +kernel

end Stilt.Grammar.Reports
