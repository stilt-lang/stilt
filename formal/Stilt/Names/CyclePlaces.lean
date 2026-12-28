import Stilt.Names.Cycles
import Stilt.Recovery.Order

/-!
# Where an import cycle is reported

Modules that depend on one another in a cycle are one group, with one E0206. It is at the last of
the `use` declarations and paths through which the modules of the group name one another
(program.no-cycles). `cycle_place` proves that this fixes the report: each group has one place,
whichever of its modules an implementation starts from, and two groups never have the same one. So
a program has as many E0206 as groups, each at its own place.
-/

namespace Stilt.Names.Cycles

open Relation (TransGen)
open Stilt.Recovery (Place lastPlace lastPlace_spec lastPlace_isSome)

/-- A `use` declaration of the module `within` that names the module `names`, or a path in it that
names an item of that other module, and where it is. A path to an item of its own module is none. -/
structure Naming (M : Type) where
  within : M
  names : M
  place : Place

variable {M : Type}

/-- A module depends on each module that it names (program.no-cycles). -/
def dependsOn (ns : List (Naming M)) (m d : M) : Prop := ∃ n ∈ ns, n.within = m ∧ n.names = d

/-- What the modules of the group of `m` name one another through. -/
def Naming.Inside (ns : List (Naming M)) (m : M) (n : Naming M) : Prop :=
  Together (dependsOn ns) m n.within ∧ Together (dependsOn ns) m n.names

/-- `p` is the place of the E0206 of the group of `m`: the last of the places through which its
modules name one another (errors.several-places). -/
def CycleAt (ns : List (Naming M)) (m : M) (p : Place) : Prop :=
  (∃ n ∈ ns, n.Inside ns m ∧ n.place = p) ∧ ∀ n ∈ ns, n.Inside ns m → n.place.le p = true

theorem Naming.Inside.move {ns : List (Naming M)} {m k : M} {n : Naming M}
    (h : n.Inside ns m) (hk : Together (dependsOn ns) k m) : n.Inside ns k :=
  ⟨hk.trans h.1, hk.trans h.2⟩

/-- **Each group of modules in a cycle has one E0206, at the last place where they name one
another** (program.no-cycles, errors.several-places): the place is there, it is the same from each
module of the group, and it is no other group's, where no two of the program's `use` declarations
and paths are at one place. -/
theorem cycle_place {ns : List (Naming M)} (apart : ns.Pairwise fun a b => a.place ≠ b.place)
    {m : M} (h : TransGen (dependsOn ns) m m) :
    ∃ p, CycleAt ns m p ∧ ∀ k q, CycleAt ns k q → (Together (dependsOn ns) k m ↔ q = p) := by
  classical
  let ps := (ns.filter fun n => decide (n.Inside ns m)).map (·.place)
  have mem {p : Place} : p ∈ ps ↔ ∃ n ∈ ns, n.Inside ns m ∧ n.place = p := by
    simp [ps, and_assoc]
  have some_ : ps ≠ [] := by
    obtain ⟨d, ⟨n, hn, hw, hd⟩, ht⟩ := cycle_has_place h
    exact List.ne_nil_of_mem (mem.2 ⟨n, hn, ⟨by rw [hw]; exact ⟨h, h⟩, by rw [hd]; exact ht⟩, rfl⟩)
  obtain ⟨p, hp⟩ := lastPlace_isSome some_
  obtain ⟨hin, hlast⟩ := lastPlace_spec hp
  have hat : CycleAt ns m p :=
    ⟨mem.1 hin, fun n hn hi => hlast _ (mem.2 ⟨n, hn, hi, rfl⟩)⟩
  refine ⟨p, hat, fun k q hq => ⟨fun hk => ?_, fun he => ?_⟩⟩
  · obtain ⟨⟨n, hn, hi, rfl⟩, hm⟩ := hq
    obtain ⟨⟨n', hn', hi', rfl⟩, hm'⟩ := hat
    exact Place.le_antisymm (hm' n hn (hi.move hk.symm)) (hm n' hn' (hi'.move hk))
  · subst he
    obtain ⟨⟨n, hn, hi, hp⟩, -⟩ := hq
    obtain ⟨⟨n', hn', hi', hp'⟩, -⟩ := hat
    have : n = n' := by
      refine eq_of_place apart hn hn' (hp.trans hp'.symm)
    subst this
    exact hi.1.trans hi'.1.symm
where
  eq_of_place {ns : List (Naming M)} (apart : ns.Pairwise fun a b => a.place ≠ b.place)
      {a b : Naming M} (ha : a ∈ ns) (hb : b ∈ ns) (h : a.place = b.place) : a = b := by
    induction ns with
    | nil => cases ha
    | cons c ns ih =>
      obtain ⟨hc, hr⟩ := List.pairwise_cons.1 apart
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd h (hc b hb')
      · exact absurd h.symm (hc a ha')
      · exact ih hr ha' hb'

/-- A program whose modules don't depend on one another in a cycle has no E0206. -/
theorem no_cycle_no_place {ns : List (Naming M)} (h : ∀ m, ¬TransGen (dependsOn ns) m m) (m : M)
    (p : Place) : ¬CycleAt ns m p :=
  fun ⟨⟨_, _, hi, _⟩, _⟩ => h m (hi.1.1.trans hi.1.2)

end Stilt.Names.Cycles
