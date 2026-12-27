import Stilt.Lexical.Terminators

/-!
# The separators that the grammar doesn't see

`Ignores` is one step of the rule of lexical.separators: a separator that comes
directly after `{`, another separator or the start of the file, or directly before
`}` or the end of the file, is ignored. `ignored_iff` shows that ignoring them in any
order leaves the same tokens, which are those that `drop` gives in one pass.
-/

namespace Stilt.Lexical

/-- The separator: a written `;` or an inserted terminator, which the grammar sees alike. -/
abbrev Tok.sep : Tok := .punct .semi

/-- One separator of a file's tokens is ignored. -/
inductive Ignores : List Tok → List Tok → Prop where
  | start {v : List Tok} : Ignores (.sep :: v) v
  | after {u v : List Tok} {a : Tok} : a = .punct .lbrace ∨ a = .sep →
      Ignores (u ++ a :: .sep :: v) (u ++ a :: v)
  | close {u v : List Tok} :
      Ignores (u ++ .sep :: .punct .rbrace :: v) (u ++ .punct .rbrace :: v)
  | stop {u : List Tok} : Ignores (u ++ [.sep]) u

/-- `Ignored ts us`: ignoring separators of `ts`, one after another, gives `us`. -/
inductive Ignored : List Tok → List Tok → Prop where
  | refl {ts : List Tok} : Ignored ts ts
  | step {ts us vs : List Tok} : Ignores ts us → Ignored us vs → Ignored ts vs

/-- No separator is left to ignore. -/
def Settled (ts : List Tok) : Prop := ∀ us, ¬ Ignores ts us

/-! ## One pass -/

variable {α : Type} (f : α → Tok)

/-- Whether the first token that isn't a separator is `}`, or there is none. -/
def closesNext : List α → Bool
  | [] => true
  | t :: ts => if f t = .sep then closesNext ts else f t = .punct .rbrace

/-- Drops the separators that are ignored. `fresh` says whether the token before is `{`, a
separator or none. -/
def dropFrom : (fresh : Bool) → List α → List α
  | _, [] => []
  | fresh, t :: ts =>
    if f t = .sep then
      if fresh || closesNext f ts then dropFrom fresh ts else t :: dropFrom true ts
    else t :: dropFrom (f t = .punct .lbrace) ts

/-- The tokens that the grammar sees. -/
def drop (ts : List α) : List α := dropFrom f true ts

theorem closesNext_map (ts : List α) : closesNext f ts = closesNext id (ts.map f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [closesNext, ih]

/-- Which separators are ignored depends on the tokens alone, and not on their places. -/
theorem dropFrom_map (fresh : Bool) (ts : List α) :
    (dropFrom f fresh ts).map f = dropFrom id fresh (ts.map f) := by
  induction ts generalizing fresh with
  | nil => rfl
  | cons t ts ih =>
    simp only [dropFrom, List.map_cons, id_eq, closesNext_map f ts]
    split
    · split
      · exact ih _
      · simp [ih]
    · simp [ih]

/-! ## The order doesn't matter -/

/-- Two endings that the pass reads alike are read alike after any beginning. -/
theorem dropFrom_congr {x y : List Tok} (hc : closesNext id x = closesNext id y)
    (hd : ∀ b, dropFrom id b x = dropFrom id b y) (u : List Tok) :
    closesNext id (u ++ x) = closesNext id (u ++ y)
      ∧ ∀ b, dropFrom id b (u ++ x) = dropFrom id b (u ++ y) := by
  induction u with
  | nil => exact ⟨hc, hd⟩
  | cons t u ih => simp [closesNext, dropFrom, ih.1, ih.2]

/-- A step leaves what the pass gives unchanged. -/
theorem Ignores.drop_eq {ts us : List Tok} (h : Ignores ts us) : drop id ts = drop id us := by
  cases h with
  | start => simp [drop, dropFrom]
  | @after u v a ha =>
    refine (dropFrom_congr ?_ ?_ u).2 true
    · rcases ha with rfl | rfl <;> simp [closesNext]
    · intro b
      rcases ha with rfl | rfl
      · simp [dropFrom]
      · cases b <;> cases h : closesNext id v <;> simp [dropFrom, closesNext, h]
  | @close u v =>
    exact (dropFrom_congr (by simp [closesNext]) (by simp [dropFrom, closesNext]) u).2 true
  | stop =>
    have := (dropFrom_congr (x := [.sep]) (y := []) (by simp [closesNext])
      (by simp [dropFrom, closesNext]) us).2 true
    simpa [drop] using this

theorem Ignored.drop_eq {ts us : List Tok} (h : Ignored ts us) : drop id ts = drop id us := by
  induction h with
  | refl => rfl
  | step h _ ih => exact h.drop_eq.trans ih

/-- What comes before a token makes a separator in its place ignored. -/
def Fresh (u : List Tok) : Prop :=
  u = [] ∨ ∃ v a, u = v ++ [a] ∧ (a = .punct .lbrace ∨ a = .sep)

theorem Fresh.ignores {u v : List Tok} (h : Fresh u) : Ignores (u ++ .sep :: v) (u ++ v) := by
  rcases h with rfl | ⟨w, a, rfl, ha⟩
  · exact .start
  · simpa using Ignores.after (u := w) (v := v) ha

theorem fresh_snoc {u : List Tok} {a : Tok} :
    Fresh (u ++ [a]) ↔ a = .punct .lbrace ∨ a = .sep := by
  constructor
  · rintro (h | ⟨v, b, h, hb⟩)
    · simp at h
    · obtain ⟨_, h⟩ := List.append_inj' h rfl
      cases h
      exact hb
  · exact fun h => .inr ⟨u, a, rfl, h⟩

/-- Tokens with nothing to ignore are what the pass gives back. -/
theorem Settled.dropFrom_eq {ts : List Tok} : ∀ {u : List Tok} {b : Bool}, Settled (u ++ ts) →
    (b = true ↔ Fresh u) → dropFrom id b ts = ts := by
  induction ts with
  | nil => intros; rfl
  | cons t ts ih =>
    intro u b hs hb
    have hs' : Settled ((u ++ [t]) ++ ts) := by simpa using hs
    by_cases ht : t = .sep
    · subst ht
      have hf : b = false := by
        cases hb' : b with
        | false => rfl
        | true => exact absurd (hb.1 hb').ignores (hs _)
      have hc : closesNext id ts = false := by
        cases ts with
        | nil => exact absurd Ignores.stop (hs _)
        | cons a v =>
          have h₁ : a ≠ .sep := by
            rintro rfl
            exact hs _ (.after (.inr rfl))
          have h₂ : a ≠ .punct .rbrace := by
            rintro rfl
            exact hs _ .close
          simp only [closesNext, id_eq, h₁, h₂, ite_false, decide_false]
      simp only [dropFrom, id_eq, ite_true, hf, hc, Bool.or_self, Bool.false_eq_true, ite_false]
      rw [ih hs' (by rw [fresh_snoc]; simp)]
    · simp only [dropFrom, id_eq, ht, ite_false]
      rw [ih hs' (by rw [fresh_snoc]; simp [ht])]

theorem Ignored.trans {ts us vs : List Tok} (h : Ignored ts us) (h' : Ignored us vs) :
    Ignored ts vs := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem dropFrom_closes {ts : List Tok} (h : closesNext id ts) (b : Bool) :
    dropFrom id b ts = dropFrom id true ts
      ∧ (dropFrom id b ts = [] ∨ ∃ v, dropFrom id b ts = .punct .rbrace :: v) := by
  induction ts with
  | nil => exact ⟨rfl, .inl rfl⟩
  | cons t ts ih =>
    by_cases ht : t = .sep
    · subst ht
      simp only [closesNext, id_eq, ite_true] at h
      simpa [dropFrom, h] using ih h
    · simp only [closesNext, id_eq, ht, ite_false, decide_eq_true_eq] at h
      subst h
      simp [dropFrom]

/-- The pass ignores separators one after another. -/
theorem ignored_dropFrom {ts : List Tok} : ∀ {u : List Tok} {b : Bool}, (b = true ↔ Fresh u) →
    Ignored (u ++ ts) (u ++ dropFrom id b ts) := by
  induction ts with
  | nil => intros; exact .refl
  | cons t ts ih =>
    intro u b hb
    by_cases ht : t = .sep
    · subst ht
      have hsep : (true = true ↔ Fresh (u ++ [Tok.sep])) := by rw [fresh_snoc]; simp
      have hrest := ih hsep
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hrest
      cases hb' : b with
      | true =>
        simp only [dropFrom, id_eq, ite_true, Bool.true_or]
        exact .step (hb.1 hb').ignores (ih (by rw [← hb, hb']))
      | false =>
        cases hc : closesNext id ts with
        | false =>
          simp only [dropFrom, id_eq, ite_true, hc, Bool.or_self, Bool.false_eq_true, ite_false]
          exact hrest
        | true =>
          simp only [dropFrom, id_eq, ite_true, hc, Bool.or_true]
          obtain ⟨he, hd⟩ := dropFrom_closes hc false
          rw [he] at hd ⊢
          refine hrest.trans (.step ?_ .refl)
          rcases hd with hd | ⟨v, hd⟩
          · rw [hd, List.append_nil]
            exact .stop
          · rw [hd]
            exact .close
    · have := ih (u := u ++ [t]) (b := decide (t = .punct .lbrace)) (by
        rw [fresh_snoc]; simp [ht])
      simpa [dropFrom, ht] using this

theorem dropFrom_length (b : Bool) (ts : List Tok) :
    (dropFrom id b ts).length ≤ ts.length := by
  induction ts generalizing b with
  | nil => simp [dropFrom]
  | cons t ts ih =>
    simp only [dropFrom, List.length_cons]
    split
    · split
      · have := ih b
        omega
      · simpa using ih true
    · simpa using ih _

theorem Ignores.length {ts us : List Tok} (h : Ignores ts us) : ts.length = us.length + 1 := by
  cases h <;> simp <;> omega

theorem ignored_drop (ts : List Tok) : Ignored ts (drop id ts) := by
  have := ignored_dropFrom (ts := ts) (u := []) (b := true) (by simp [Fresh])
  simpa [drop] using this

theorem settled_drop (ts : List Tok) : Settled (drop id ts) := by
  intro us h
  have he := h.drop_eq
  rw [← (ignored_drop ts).drop_eq] at he
  have h₁ := h.length
  have h₂ : (drop id us).length ≤ us.length := dropFrom_length true us
  rw [← he] at h₂
  omega

/-- Ignoring separators in any order, until none is left to ignore, gives the tokens that one pass
gives (lexical.separators). -/
theorem ignored_iff {ts us : List Tok} : Ignored ts us ∧ Settled us ↔ us = drop id ts := by
  constructor
  · rintro ⟨h, hs⟩
    rw [h.drop_eq]
    exact (Settled.dropFrom_eq (u := []) (by simpa using hs) (by simp [Fresh])).symm
  · rintro rfl
    exact ⟨ignored_drop ts, settled_drop ts⟩

/-- The last statement of a block needs no separator, and a written `;` beside an inserted one
changes nothing (lexical.separators). -/
example : drop id [.sep, .punct .lbrace, .sep, .lower ['a'], .sep, .sep, .lower ['b'], .sep,
      .punct .rbrace, .sep]
    = [.punct .lbrace, .lower ['a'], .sep, .lower ['b'], .punct .rbrace] := by decide

end Stilt.Lexical
