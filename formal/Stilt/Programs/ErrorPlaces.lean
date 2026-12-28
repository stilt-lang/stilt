import Stilt.Names.Bodies

/-!
# Where the panic of code with an error is

A program with errors panics with the kind `check-error` where it reaches a body with one. The panic
is located at the name of the body's function, method or constant, or at the `impl` keyword of the
impl that lacks the method that was called (program.check-error-report). `place_tells` proves that
the place says which of them it was: two are never reported at one place. With
`Stilt.Names.Located`, which gives the place back from a report's line and column, a panic's report
leads to the declaration to correct.
-/

namespace Stilt.Names.Bodies

/-- What a `check-error` panic is about: a body with an error, or an impl that lacks a method. -/
inductive Source where
  | body (b : Body)
  | lacks (i : Item)

/-- Whether a file holds what a panic is about. -/
def Source.In (is : List Item) : Source → Prop
  | .body b => ∃ i ∈ is, b ∈ i.bodies
  | .lacks i => i ∈ is ∧ ∃ k t ms, i = .impl k t ms

/-- The token at which the panic is, when `name` gives that of a declaration's name
(program.check-error-report). -/
def Source.place (name : Decl → Nat) : Source → Nat
  | .body b => name b.decl
  | .lacks (.impl k _ _) => k
  | .lacks (.alone d) => d.first

theorem File.within {lo : Nat} {is : List Item} (h : File lo is) {i : Item} (hi : i ∈ is) :
    ∃ a b, lo ≤ a ∧ i.Within a b := by
  induction h with
  | nil => cases hi
  | cons w _ ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, _, Nat.le_refl _, w⟩
    · obtain ⟨a, b, ha, h⟩ := ih hi
      exact ⟨a, b, Nat.le_trans w.le ha, h⟩

/-- Two impls of a file have their keywords at different places. -/
theorem one_keyword {lo : Nat} {is : List Item} (h : File lo is) {k t t' : Nat}
    {ms ms' : List Decl} (hi : .impl k t ms ∈ is) (hj : .impl k t' ms' ∈ is) :
    Item.impl k t ms = .impl k t' ms' := by
  induction h with
  | nil => cases hi
  | cons w f ih =>
    have after : ∀ {t ms}, Item.impl k t ms ∈ _ → _ ≤ k := fun h => keyword_after f h
    have before : ∀ {t ms lo mid}, (Item.impl k t ms).Within lo mid → k < mid := by
      intro t ms lo mid w
      have := w.2.1
      have := w.2.2.le
      omega
    rcases List.mem_cons.1 hi with rfl | mi <;> rcases List.mem_cons.1 hj with hj' | mj
    · exact hj'.symm
    · have := after mj; have := before w; omega
    · subst hj'; have := after mi; have := before w; omega
    · exact ih mi mj

/-- **The place of a `check-error` panic says what had the error** (program.check-error-report):
when each declaration's name is a token of it, two bodies with an error, or two impls that lack a
method, or one of each, are at different places. -/
theorem place_tells {lo : Nat} {is : List Item} (h : File lo is) {name : Decl → Nat}
    (hn : ∀ i ∈ is, ∀ b ∈ i.bodies, b.decl.first ≤ name b.decl ∧ name b.decl ≤ b.decl.last)
    {s s' : Source} (hs : s.In is) (hs' : s'.In is) (he : s.place name = s'.place name) :
    s = s' := by
  have apart : ∀ {b k t ms}, (∃ i ∈ is, b ∈ i.bodies) → Item.impl k t ms ∈ is →
      name b.decl ≠ k := by
    rintro b k t ms ⟨i, hi, hb⟩ hj rfl
    have := keyword_none h hj hi hb
    have := hn i hi b hb
    simp_all [Body.holds]
  cases s with
  | body b =>
    cases s' with
    | body c =>
      obtain ⟨i, hi, hb⟩ := hs
      obtain ⟨j, hj, hc⟩ := hs'
      simp only [Source.place] at he
      have hb' := hn i hi b hb
      have hc' := hn j hj c hc
      rw [he] at hb'
      rw [one_body h hj hc hc' hi hb (by simp [Body.holds, hb'])]
    | lacks i =>
      obtain ⟨hi, k, t, ms, rfl⟩ := hs'
      exact absurd he (apart hs hi)
  | lacks i =>
    obtain ⟨hi, k, t, ms, rfl⟩ := hs
    cases s' with
    | body c => exact absurd he.symm (apart hs' hi)
    | lacks j =>
      obtain ⟨hj, k', t', ms', rfl⟩ := hs'
      cases he
      rw [one_keyword h hi hj]

/-- At the start of the header, or of the declaration, the place would name every method of the
block: an impl whose header has an error holds it in each of them. -/
example : let i := Item.impl 0 3 [⟨4, 9⟩, ⟨10, 15⟩]
    i.bodies.map (·.holds 1) = [true, true] ∧
      i.bodies.map (fun b => Source.place (·.first + 1) (.body b)) = [5, 11] := by decide

end Stilt.Names.Bodies
