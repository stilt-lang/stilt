import Stilt.Names.Cycles

/-!
# Where an impl may stand

A trait has at most one impl for a type constructor (traits.coherence), in the whole program.
A module is checked against the modules it depends on alone, so it can't see an impl that a
module beside it holds. The orphan rule is what makes this enough: an impl is in its trait's
module or in its type's (traits.orphan-rule). An impl names both, so its module depends on
both, and modules depend on one another in no circle (program.no-cycles). So two impls of one
trait for one type can't stand in two modules (`one_home`), and a program where no module has
two of its own has no two at all (`coherent`).

Each condition is needed: without the orphan rule, or with circles, two modules that each pass
their check give one type two impls (`orphans_clash`, `circles_clash`).
-/

namespace Stilt.Names.Impls

open Relation (TransGen)

/-- An impl of a trait for a type constructor, with the module that holds it. -/
structure Impl (M T C : Type) where
  home : M
  trait : T
  type : C
  deriving DecidableEq, Repr

/-- The homes of the traits and of the types: the modules that declare them. -/
structure Homes (M T C : Type) where
  trait : T → M
  type : C → M

variable {M T C : Type}

/-- Not an orphan: the impl is in its trait's module or in its type's. An orphan is E0303. -/
def Impl.Placed (H : Homes M T C) (i : Impl M T C) : Prop :=
  i.home = H.trait i.trait ∨ i.home = H.type i.type

/-- An impl names its trait and its type, so its module depends on their homes, itself aside
(program.no-cycles). -/
def Impl.Named (H : Homes M T C) (dep : M → M → Prop) (i : Impl M T C) : Prop :=
  (H.trait i.trait ≠ i.home → dep i.home (H.trait i.trait)) ∧
    (H.type i.type ≠ i.home → dep i.home (H.type i.type))

/-- Two impls overlap when they give one trait to one type constructor (traits.coherence). -/
def Overlap (i j : Impl M T C) : Prop := i.trait = j.trait ∧ i.type = j.type

/-- Two impls of one trait for one type stand in one module (traits.orphan-rule). -/
theorem one_home {H : Homes M T C} {dep : M → M → Prop} (acyclic : ∀ m, ¬TransGen dep m m)
    {i j : Impl M T C} (hi : i.Placed H) (hj : j.Placed H) (ni : i.Named H dep)
    (nj : j.Named H dep) (h : Overlap i j) : i.home = j.home := by
  obtain ⟨ht, hc⟩ := h
  -- With one in the trait's module and one in the type's, each module depends on the other.
  have circle : ∀ {i j : Impl M T C}, i.trait = j.trait → i.type = j.type →
      i.Named H dep → j.Named H dep → i.home = H.trait i.trait → j.home = H.type j.type →
      i.home = j.home := by
    intro i j ht hc ni nj hi hj
    refine Classical.byContradiction fun hne => ?_
    have a : dep i.home j.home := by
      have := ni.2
      rw [hc, ← hj] at this
      exact this (Ne.symm hne)
    have b : dep j.home i.home := by
      have := nj.1
      rw [← ht, ← hi] at this
      exact this hne
    exact acyclic _ ((TransGen.single a).tail b)
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · rw [hi, hj, ht]
  · exact circle ht hc ni nj hi hj
  · exact (circle ht.symm hc.symm nj ni hj hi).symm
  · rw [hi, hj, hc]

/-- No two impls of a list overlap, whatever modules hold them. -/
def Coherent (is : List (Impl M T C)) : Prop := is.Pairwise fun i j => ¬Overlap i j

/-- A program is coherent when each module's own impls are: the check that a module makes
against the modules it depends on finds every overlap of the program, so no package can break
another by an impl that neither sees (traits.orphan-rule). -/
theorem coherent [DecidableEq M] {H : Homes M T C} {dep : M → M → Prop}
    (acyclic : ∀ m, ¬TransGen dep m m) {is : List (Impl M T C)}
    (placed : ∀ i ∈ is, i.Placed H) (named : ∀ i ∈ is, i.Named H dep)
    (own : ∀ m, Coherent (is.filter (·.home = m))) : Coherent is := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
      refine .cons (fun j hj hij => ?_) (ih (fun j hj => placed j (.tail _ hj))
        (fun j hj => named j (.tail _ hj)) fun m => ?_)
      · have home := one_home acyclic (placed i (.head _)) (placed j (.tail _ hj))
          (named i (.head _)) (named j (.tail _ hj)) hij
        have := own i.home
        simp only [Coherent, List.filter_cons, decide_true, ite_true, List.pairwise_cons] at this
        exact this.1 j (List.mem_filter.mpr ⟨hj, by simp [home]⟩) hij
      · have := own m
        simp only [Coherent, List.filter_cons] at this
        split at this
        · exact (List.pairwise_cons.mp this).2
        · exact this

/-- The impl of a trait for a type, among those of a program. -/
def find [DecidableEq T] [DecidableEq C] (is : List (Impl M T C)) (t : T) (c : C) :
    Option (Impl M T C) := is.find? fun i => i.trait = t ∧ i.type = c

/-- The impl that a type has is the one its two homes give, so what the rest of the program
holds never matters to it (traits.orphan-rule). -/
theorem find_at_homes [DecidableEq M] [DecidableEq T] [DecidableEq C] {H : Homes M T C}
    {is : List (Impl M T C)} (placed : ∀ i ∈ is, i.Placed H) (t : T) (c : C) :
    find is t c = find (is.filter fun i => i.home = H.trait t ∨ i.home = H.type c) t c := by
  unfold find
  induction is with
  | nil => rfl
  | cons i is ih =>
      have ih := ih fun j hj => placed j (.tail _ hj)
      by_cases h : i.trait = t ∧ i.type = c
      · obtain ⟨rfl, rfl⟩ := h
        have := placed i (.head _)
        rw [List.filter_cons_of_pos (by simpa [Impl.Placed] using this)]
        simp
      · rw [List.find?_cons_of_neg (by simpa using h), ih, List.filter_cons]
        split
        · rw [List.find?_cons_of_neg (by simpa using h)]
        · rfl

/-- A module that is neither home adds no impl: no module gives `f64` an impl of `Hash`, both
of `std.prelude` (traits.orphan-rule). -/
theorem closed {H : Homes M T C} {i : Impl M T C} (h : i.Placed H) {m : M}
    (ht : H.trait i.trait = m) (hc : H.type i.type = m) : i.home = m := by
  rcases h with h | h
  · exact h.trans ht
  · exact h.trans hc

/-! ## Both conditions are needed -/

/-- Four modules: a trait's, a type's, and two that depend on both. -/
inductive Four where
  | trait | type | left | right
  deriving DecidableEq, Repr

def fourHomes : Homes Four Unit Unit := ⟨fun _ => .trait, fun _ => .type⟩

/-- `left` and `right` each depend on the trait's module and on the type's. -/
def fourDep : Four → Four → Prop
  | .left, .trait | .left, .type | .right, .trait | .right, .type => True
  | _, _ => False

theorem fourDep_acyclic (m : Four) : ¬TransGen fourDep m m := by
  have last : ∀ {a b : Four}, TransGen fourDep a b → b = .trait ∨ b = .type := by
    intro a b h
    cases h with
    | single e => cases a <;> cases b <;> simp_all [fourDep]
    | tail _ e => rename_i c _; cases c <;> cases b <;> simp_all [fourDep]
  intro h
  obtain ⟨d, hd, _⟩ := Cycles.first_step h
  rcases last h with rfl | rfl <;> cases d <;> simp [fourDep] at hd

/-- Two orphans: each module sees one impl, no module sees both, and the type has two. -/
theorem orphans_clash :
    let is : List (Impl Four Unit Unit) := [⟨.left, (), ()⟩, ⟨.right, (), ()⟩]
    (∀ i ∈ is, i.Named fourHomes fourDep) ∧
      (∀ m, Coherent (is.filter (·.home = m))) ∧ ¬Coherent is := by
  refine ⟨by simp [Impl.Named, fourHomes, fourDep], fun m => ?_, by simp [Coherent, Overlap]⟩
  cases m <;> simp [Coherent]

/-- Two modules that depend on each other: the trait's gives the type an impl, and so does
the type's. Neither is an orphan. -/
theorem circles_clash :
    let H : Homes Bool Unit Unit := ⟨fun _ => true, fun _ => false⟩
    let is : List (Impl Bool Unit Unit) := [⟨true, (), ()⟩, ⟨false, (), ()⟩]
    (∀ i ∈ is, i.Placed H) ∧ (∀ i ∈ is, i.Named H fun _ _ => True) ∧
      (∀ m, Coherent (is.filter (·.home = m))) ∧ ¬Coherent is := by
  refine ⟨by simp [Impl.Placed], by simp [Impl.Named], fun m => ?_, by simp [Coherent, Overlap]⟩
  cases m <;> simp [Coherent]

end Stilt.Names.Impls
