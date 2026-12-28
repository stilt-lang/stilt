import Stilt.Builds.Heap

/-!
# What a program still reaches

The heap of `Stilt.Builds.Heap`, read as a graph: an object leads to those that it holds a
reference to. What a running program holds is a list of words, its **roots**: bindings,
parameters and temporaries, with the constants, whose count is 0. An object is **reached** when a
path leads to it from one of these (cycles.freeing).

An object is any cell: a list, a record, a closure, or the handle of a `Shared<T>`, whose cell
holds the shared value. Nothing here asks the graph to be free of cycles.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

/-- An object was made and isn't freed. -/
def Live (h : Heap) (a : Nat) : Prop := ∃ c, h.cell? a = some c

/-- The object at `a` holds a reference to the one at `b`. -/
def Edge (h : Heap) (a b : Nat) : Prop := ∃ c, h.cell? a = some c ∧ .ref b ∈ c.items

/-- A path of references, of any length, leads from the object at `a` to the one at `b`. -/
inductive Path (h : Heap) (a : Nat) : Nat → Prop
  | refl : Path h a a
  | tail {b c : Nat} : Path h a b → Edge h b c → Path h a c

/-- A path of one reference or more, so that `Chain h a a` is a cycle. -/
def Chain (h : Heap) (a b : Nat) : Prop := ∃ m, Path h a m ∧ Edge h m b

/-- What the program holds without counting it: a constant, whose count is 0. -/
def Constant (h : Heap) (a : Nat) : Prop := ∃ c, h.cell? a = some c ∧ c.rc = 0

/-- A root of the program: one of the words `ws`, or a constant. -/
def Root (h : Heap) (ws : List Word) (a : Nat) : Prop := .ref a ∈ ws ∨ Constant h a

/-- A path leads to the object at `a` from something that the program holds. -/
def Reached (h : Heap) (ws : List Word) (a : Nat) : Prop := ∃ r, Root h ws r ∧ Path h r a

variable {h : Heap} {ws : List Word} {a b c : Nat}

theorem Path.trans (p : Path h a b) (q : Path h b c) : Path h a c := by
  induction q with
  | refl => exact p
  | tail _ e ih => exact ih.tail e

theorem Edge.path (e : Edge h a b) : Path h a b := Path.refl.tail e

theorem Chain.path : Chain h a b → Path h a b
  | ⟨_, p, e⟩ => p.tail e

theorem Edge.chain (e : Edge h a b) : Chain h a b := ⟨a, .refl, e⟩

theorem Chain.trans (p : Chain h a b) : Chain h b c → Chain h a c
  | ⟨_, q, e⟩ => ⟨_, p.path.trans q, e⟩

/-- A path from the object at `a` stays there or begins with a reference. -/
theorem Path.head (p : Path h a b) : a = b ∨ ∃ m, Edge h a m ∧ Path h m b := by
  induction p with
  | refl => exact .inl rfl
  | tail _ e ih =>
    rcases ih with rfl | ⟨m, e', q⟩
    · exact .inr ⟨_, e, .refl⟩
    · exact .inr ⟨m, e', q.tail e⟩

theorem Reached.path (r : Reached h ws a) (p : Path h a b) : Reached h ws b := by
  obtain ⟨x, hx, q⟩ := r
  exact ⟨x, hx, q.trans p⟩

theorem Reached.root (r : Root h ws a) : Reached h ws a := ⟨a, r, .refl⟩

theorem Root.mono {ws' : List Word} (hs : ∀ w ∈ ws, w ∈ ws') : Root h ws a → Root h ws' a
  | .inl hm => .inl (hs _ hm)
  | .inr hc => .inr hc

theorem Reached.mono {ws' : List Word} (hs : ∀ w ∈ ws, w ∈ ws') :
    Reached h ws a → Reached h ws' a
  | ⟨r, hr, p⟩ => ⟨r, hr.mono hs, p⟩

/-- An object with an address is within the heap. -/
theorem Live.lt : Live h a → a < h.length
  | ⟨_, hc⟩ => Heap.cell?_lt hc

theorem Edge.live : Edge h a b → Live h a
  | ⟨c, hc, _⟩ => ⟨c, hc⟩

/-- The heap's lists hold a reference to the object at `b` exactly when an object leads to it. -/
theorem refs_pos : 0 < h.refs b ↔ ∃ a, Edge h a b := by
  constructor
  · intro hp
    unfold Heap.refs at hp
    have : ∃ o ∈ h, 0 < Builds.countIn (.ref b) o := by
      induction h with
      | nil => simp at hp
      | cons o os ih =>
        rw [List.map_cons, List.sum_cons] at hp
        by_cases ho : 0 < Builds.countIn (.ref b) o
        · exact ⟨o, List.mem_cons_self, ho⟩
        · obtain ⟨o', hm, h'⟩ := ih (by omega)
          exact ⟨o', List.mem_cons_of_mem _ hm, h'⟩
    obtain ⟨o, hm, ho⟩ := this
    obtain ⟨a, ha, hget⟩ := List.getElem_of_mem hm
    cases o with
    | none => simp [Builds.countIn] at ho
    | some c =>
      exact ⟨a, c, Heap.cell?_eq_some.2 (by rw [List.getElem?_eq_getElem ha, hget]),
        List.count_pos_iff.1 ho⟩
  · rintro ⟨a, c, hc, hm⟩
    have := Heap.count_le_refs hc b
    have := List.count_pos_iff.2 hm
    omega

/-- Among finitely many numbers with a strict order, one has none below it. -/
theorem exists_least {r : Nat → Nat → Prop} (ht : ∀ {a b c}, r a b → r b c → r a c) (n : Nat) :
    ∀ P : Nat → Prop, (∀ x, P x → x < n) → (∀ x, P x → ¬ r x x) → (∃ x, P x) →
      ∃ m, P m ∧ ∀ y, P y → ¬ r y m := by
  induction n with
  | zero => exact fun P hn _ ⟨x, hx⟩ => absurd (hn x hx) (by omega)
  | succ n ih =>
    intro P hn hi ⟨x, hx⟩
    by_cases hs : ∃ y, P y ∧ y < n
    · obtain ⟨m, ⟨hm, hlt⟩, hl⟩ := ih (fun y => P y ∧ y < n) (fun _ h => h.2)
        (fun y h => hi y h.1) hs
      by_cases hlast : P n ∧ r n m
      · refine ⟨n, hlast.1, fun y hy hr => ?_⟩
        by_cases he : y = n
        · exact hi n hlast.1 (he ▸ hr)
        · exact hl y ⟨hy, by have := hn y hy; omega⟩ (ht hr hlast.2)
      · refine ⟨m, hm, fun y hy hr => ?_⟩
        by_cases he : y = n
        · exact hlast ⟨he ▸ hy, he ▸ hr⟩
        · exact hl y ⟨hy, by have := hn y hy; omega⟩ hr
    · have only : ∀ y, P y → y = n := fun y hy =>
        Classical.byContradiction fun he => hs ⟨y, hy, by have := hn y hy; omega⟩
      exact ⟨x, hx, fun y hy hr => hi x hx (by rwa [only y hy, ← only x hx] at hr)⟩

end Counts

end Stilt
