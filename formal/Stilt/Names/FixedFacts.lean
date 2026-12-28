import Stilt.Names.Fixes

/-!
# The facts of a program after the fix of a duplicate body

`Stilt.Names.Fixes` proves that the fix of W0302 changes no value. This module is about the facts
that are inferred of the functions, over the graph of who calls whom. The later function calls the
first in place of all that its body called, so it has the `panic` and the `alloc` that its body had,
from the first (`fixed_facts`).

The fact `div` is about the graph itself: two functions that call each other have it, where a
function that calls itself may not (facts.shrinking-recursion). So the fix adds no `div` where the
bodies don't name the later function (`fixed_div`), and it can where they do: a copy that still
calls its original, which calls itself, becomes one of two functions that call each other
(`needs_unnamed`).
-/

namespace Stilt.Names.Fixes

/-- The functions that each function calls, and whether the calls that a function makes of itself
all shrink or all descend, which is all that `div` asks of a body
(facts.descending-self-calls, facts.shrinking-recursion). -/
structure Graph where
  calls : Nat → List Nat
  falls : Nat → Bool

/-- `G.To f g`: `f` is `g`, or calls it in one step or more. -/
inductive Graph.To (G : Graph) (f : Nat) : Nat → Prop
  | refl : G.To f f
  | step {g h : Nat} : G.To f g → h ∈ G.calls g → G.To f h

/-- A function has a fact that `own` gives to bodies when its body has it, or when it calls a
function that has it (facts.inference). -/
def Graph.Has (G : Graph) (own : Nat → Prop) (f : Nat) : Prop := ∃ g, G.To f g ∧ own g

/-- A call that can run for ever: one of itself that neither shrinks nor descends, or one of another
function that calls back. -/
def Graph.Loops (G : Graph) (f : Nat) : Prop :=
  (f ∈ G.calls f ∧ G.falls f = false) ∨ ∃ g ∈ G.calls f, g ≠ f ∧ G.To g f

/-- The fact `div` (facts.div). -/
def Graph.Div (G : Graph) (f : Nat) : Prop := G.Has G.Loops f

/-- The graph after the fix: the later function calls the first, and nothing else. -/
def Graph.fixed (G : Graph) (later first : Nat) : Graph :=
  { G with calls := fun f => if f = later then [first] else G.calls f }

variable {G : Graph} {later first f g h : Nat}

theorem Graph.To.trans (a : G.To f g) (b : G.To g h) : G.To f h := by
  induction b with
  | refl => exact a
  | step _ hc ih => exact ih.step hc

theorem Graph.To.one (h : g ∈ G.calls f) : G.To f g := .step .refl h

/-- A function that reaches another does so through a call that isn't of itself. -/
theorem Graph.To.leaves (h : G.To f g) : f = g ∨ ∃ c ∈ G.calls f, c ≠ f ∧ G.To c g := by
  induction h with
  | refl => exact .inl rfl
  | @step g h hg hc ih =>
    by_cases hf : h = f
    · exact .inl hf.symm
    · rcases ih with rfl | ⟨c, hc', hn, ht⟩
      · exact .inr ⟨h, hc, hf, .refl⟩
      · exact .inr ⟨c, hc', hn, ht.step hc⟩

theorem Graph.Has.of_to {own : Nat → Prop} (h : G.To f g) : G.Has own g → G.Has own f
  | ⟨s, hs, ho⟩ => ⟨s, h.trans hs, ho⟩

section

variable (hne : first ≠ later) (same : G.calls first = G.calls later)
include hne same

/-- What a function reaches, it reaches after the fix. -/
theorem Graph.To.after (h : G.To f g) : (G.fixed later first).To f g := by
  induction h with
  | refl => exact .refl
  | @step g h _ hc ih =>
    by_cases hg : g = later
    · subst hg
      refine (ih.step (h := first) (by simp [fixed])).step ?_
      simpa [fixed, hne, same] using hc
    · exact ih.step (by simpa [fixed, hg] using hc)

/-- What a function reaches after the fix, it reached before, but for the first function, which it
may reach through the later one alone. -/
theorem Graph.To.before (h : (G.fixed later first).To f g) :
    G.To f g ∨ first = g ∧ G.To f later := by
  induction h with
  | refl => exact .inl .refl
  | @step g h _ hc ih =>
    rcases ih with ih | ⟨rfl, ih⟩
    · by_cases hg : g = later
      · subst hg
        exact .inr ⟨Eq.symm (by simpa [fixed] using hc), ih⟩
      · exact .inl (ih.step (by simpa [fixed, hg] using hc))
    · exact .inl (ih.step (by simpa [fixed, hne, same] using hc))

/-- **The fix keeps the facts of each function** that bodies have and callers inherit, such as
`panic` and `alloc`: the two bodies are the same, so each has what the other has, and a call adds
nothing of its own (docs.duplicate-body-fix). -/
theorem fixed_facts {own : Nat → Prop} (alike : own first ↔ own later) (f : Nat) :
    (G.fixed later first).Has (fun g => g ≠ later ∧ own g) f ↔ G.Has own f := by
  constructor
  · rintro ⟨g, hg, -, ho⟩
    rcases hg.before hne same with hg | ⟨rfl, hl⟩
    · exact ⟨g, hg, ho⟩
    · exact ⟨later, hl, alike.1 ho⟩
  · rintro ⟨g, hg, ho⟩
    by_cases hl : g = later
    · subst hl
      exact ⟨first, (hg.after hne same).step (by simp [Graph.fixed]), hne, alike.2 ho⟩
    · exact ⟨g, hg.after hne same, hl, ho⟩

omit hne in
/-- What gives the first function `div` gives it to the later one. -/
theorem Graph.Div.shared (h : G.Div first) : G.Div later := by
  obtain ⟨s, hs, hl⟩ := h
  have through {c : Nat} (hc : c ∈ G.calls first) (hcs : G.To c s) : G.Div later :=
    ⟨s, (Graph.To.one (same ▸ hc)).trans hcs, hl⟩
  rcases hs.leaves with rfl | ⟨c, hc, -, hcs⟩
  · rcases hl with ⟨hc, _⟩ | ⟨c, hc, -, hcs⟩
    · exact through hc .refl
    · exact through hc hcs
  · exact through hc hcs

/-- A function whose body has a site of `div` after the fix had `div` before it. -/
theorem Graph.Loops.before (unnamed : later ∉ G.calls first)
    (hl : (G.fixed later first).Loops g) : G.Div g := by
  by_cases hgl : g = later
  · subst hgl
    have hf : (G.fixed g first).To first g := by
      rcases hl with ⟨hc, _⟩ | ⟨c, hc, -, ht⟩
      · exact absurd (by simpa [Graph.fixed] using hc : g = first).symm hne
      · obtain rfl : c = first := by simpa [Graph.fixed] using hc
        exact ht
    rcases hf.before hne same with hf | ⟨he, _⟩
    · rcases hf.leaves with he | ⟨c, hc, -, ht⟩
      · exact absurd he hne
      · exact ⟨g, .refl, .inr ⟨c, same ▸ hc, fun he => unnamed (he ▸ hc), ht⟩⟩
    · exact absurd he hne
  · rcases hl with ⟨hc, hw⟩ | ⟨c, hc, hn, ht⟩
    · exact ⟨g, .refl, .inl ⟨by simpa [Graph.fixed, hgl] using hc, hw⟩⟩
    · replace hc : c ∈ G.calls g := by simpa [Graph.fixed, hgl] using hc
      rcases ht.before hne same with ht | ⟨rfl, hl⟩
      · exact ⟨g, .refl, .inr ⟨c, hc, hn, ht⟩⟩
      · exact ⟨later, (Graph.To.one hc).trans hl,
          .inr ⟨c, same ▸ hc, fun he => unnamed (he ▸ hc), hl⟩⟩

/-- **The fix gives no function `div`, and takes it from none**, where the bodies don't name the
later function (docs.duplicate-body-fix). -/
theorem fixed_div (unnamed : later ∉ G.calls first) (f : Nat) :
    (G.fixed later first).Div f ↔ G.Div f := by
  constructor
  · rintro ⟨g, hg, hl⟩
    have hd := hl.before hne same unnamed
    rcases hg.before hne same with hg | ⟨rfl, ht⟩
    · exact hd.of_to hg
    · exact (hd.shared same).of_to ht
  · rintro ⟨g, hg, hl⟩
    refine ⟨g, hg.after hne same, ?_⟩
    by_cases hgl : g = later
    · subst hgl
      rcases hl with ⟨hc, _⟩ | ⟨c, hc, -, ht⟩
      · exact absurd (same ▸ hc) unnamed
      · refine .inr ⟨first, by simp [Graph.fixed], hne, ?_⟩
        exact .trans (.one (by simpa [Graph.fixed, hne, same] using hc)) (ht.after hne same)
    · rcases hl with ⟨hc, hw⟩ | ⟨c, hc, hn, ht⟩
      · exact .inl ⟨by simpa [Graph.fixed, hgl] using hc, hw⟩
      · exact .inr ⟨c, by simpa [Graph.fixed, hgl] using hc, hn, ht.after hne same⟩

end

/-- `total_to`, the function `1`, calls itself on less. -/
def copied : Graph := ⟨fun f => if f ≤ 1 then [1] else [], fun _ => true⟩

/-- `total_to` has no `div`, and `sum_to`, the function `0`, is a copy that still calls it. The fix
of `total_to` makes the two call each other, so both have `div`: a program that says `without div`
has two errors after it. So W0302 offers no fix there (docs.duplicate-body-fix). -/
theorem needs_unnamed : copied.calls 0 = copied.calls 1 ∧ ¬copied.Div 0 ∧ ¬copied.Div 1 ∧
    (copied.fixed 1 0).Div 0 ∧ (copied.fixed 1 0).Div 1 := by
  have reached {f g : Nat} (h : copied.To f g) (hf : f ≤ 1) : g = f ∨ g = 1 := by
    induction h with
    | refl => exact .inl rfl
    | @step g h _ hc ih =>
      have : g ≤ 1 := by omega
      exact .inr (by simpa [copied, this] using hc)
  have none {f : Nat} (hf : f ≤ 1) : ¬copied.Div f := by
    rintro ⟨g, hg, hl⟩
    have hg : g ≤ 1 := by have := reached hg hf; omega
    rcases hl with ⟨_, h⟩ | ⟨c, hc, hn, ht⟩
    · cases h
    · obtain rfl : c = 1 := by simpa [copied, hg] using hc
      have := reached ht (Nat.le_refl 1)
      omega
  have back : (copied.fixed 1 0).Div 1 :=
    ⟨1, .refl, .inr ⟨0, by simp [Graph.fixed], by decide, .one (by simp [Graph.fixed, copied])⟩⟩
  exact ⟨rfl, none (by decide), none (by decide),
    back.of_to (.one (by simp [Graph.fixed, copied])), back⟩

end Stilt.Names.Fixes
