import Stilt.Counts.Leaks

/-!
# The candidates of a collection

A collection of cycles doesn't look at the whole heap: it starts from the objects that a release
left referenced, its **candidates**, since the last reference to a cycle that goes leaves the
cycle's counts above zero. `Suspected h ws C` says that this misses nothing: an object that nothing
reaches is one that a candidate of `C` leads to. Every step of a program keeps it
(`Suspected.step`), a release once it adds the object that it leaves referenced
(`Suspected.letGo`).

The runtime adds only an object that threads may share, since what a handle reaches is marked so and
a cycle goes through a handle. `Suspected.letGo_unmarked` proves that this misses nothing either.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

/-- The program reaches each object that is there, or a candidate leads to it. -/
def Suspected (h : Heap) (ws : List Word) (C : List Nat) : Prop :=
  ∀ a, Live h a → Reached h ws a ∨ ∃ c ∈ C, Path h c a

variable {h h' : Heap} {ws ws' : List Word} {C C' : List Nat} {a b : Nat}

/-- Without cycles, nothing is there that the program doesn't reach, so there is nothing to
suspect. -/
theorem Right.suspected (r : Right h ws) (hno : ∀ b, ¬ Chain h b b) : Suspected h ws [] :=
  fun a hl => .inl (Classical.byContradiction fun hn => by
    obtain ⟨b, hc, _⟩ := r.leak hl hn
    exact hno b hc)

/-- **What a step must do for the candidates to miss nothing.** Each root goes on being reached,
becomes a candidate or is freed; each reference goes on leading where it did, or what it led to is
reached; and a new object is reached. -/
theorem Suspected.step (s : Suspected h ws C) (hC : ∀ c ∈ C, c ∈ C')
    (hroot : ∀ r, Root h ws r → ¬ Live h' r ∨ Reached h' ws' r ∨ r ∈ C')
    (hedge : ∀ x y, Edge h x y → Edge h' x y ∨ Reached h' ws' y)
    (hnew : ∀ x, Live h' x → Live h x ∨ Reached h' ws' x) : Suspected h' ws' C' := by
  -- Along a path from a root or a candidate, each object is freed, reached or led to.
  have along : ∀ {r x}, (¬ Live h' r ∨ Reached h' ws' r ∨ r ∈ C') → Path h r x →
      ¬ Live h' x ∨ Reached h' ws' x ∨ ∃ c ∈ C', Path h' c x := by
    intro r x hr p
    induction p with
    | refl => exact hr.imp id (Or.imp id fun hm => ⟨r, hm, .refl⟩)
    | tail _ e ih =>
      rcases hedge _ _ e with e' | hy
      · rcases ih with hd | hx | ⟨c, hc, q⟩
        · exact absurd e'.live hd
        · exact .inr (.inl (hx.path e'.path))
        · exact .inr (.inr ⟨c, hc, q.tail e'⟩)
      · exact .inr (.inl hy)
  intro x hl
  rcases hnew x hl with hlx | hr
  · rcases s x hlx with ⟨r, hr, p⟩ | ⟨c, hc, p⟩
    · exact (along (hroot r hr) p).resolve_left fun hn => hn hl
    · exact (along (.inr (.inr (hC c hc))) p).resolve_left fun hn => hn hl
  · exact .inl hr

/-- The candidates once a word is released: the object that this leaves referenced is one more. -/
def suspect (h : Heap) (C : List Nat) : Word → List Nat
  | .num _ => C
  | .ref a =>
    match h.cell? a with
    | none => C
    | some c => if c.rc ≤ 1 then C else a :: C

/-- **A release misses nothing**, once the object that it leaves referenced is a candidate. -/
theorem Suspected.letGo {w : Word} (s : Suspected h (w :: ws) C) (r : Right h (w :: ws)) :
    Suspected (Builds.letGo h w).1 ((Builds.letGo h w).2 ++ ws) (suspect h C w) := by
  obtain ⟨r', sh⟩ := r.letGo
  have hnew : ∀ x, Live (Builds.letGo h w).1 x → Live h x ∨
      Reached (Builds.letGo h w).1 ((Builds.letGo h w).2 ++ ws) x := fun x hl => .inl (sh.live hl)
  have hconst : ∀ x, Constant h x → Constant (Builds.letGo h w).1 x := fun x ⟨c, hc, h0⟩ =>
    ⟨c, sh.constant x c hc h0, h0⟩
  have hrest : ∀ x, .ref x ∈ ws →
      Reached (Builds.letGo h w).1 ((Builds.letGo h w).2 ++ ws) x := fun x hm =>
    .root (.inl (List.mem_append_right _ hm))
  cases w with
  | num n =>
    refine s.step (fun _ => id) (fun x hx => ?_) (fun x y e => .inl e) hnew
    rcases hx with hm | hc
    · exact .inr (.inl (hrest x (by simpa using hm)))
    · exact .inr (.inl (.root (.inr (hconst x hc))))
  | ref a =>
    obtain ⟨c, hc⟩ := r.held a List.mem_cons_self
    have hsub : ∀ x ∈ C, x ∈ suspect h C (.ref a) := fun x hx => by
      simp only [suspect, hc]
      split
      · exact hx
      · exact List.mem_cons_of_mem _ hx
    have hkinds : c.rc = 0 ∨ c.rc = 1 ∨ 1 < c.rc := by omega
    refine s.step hsub (fun x hx => ?_) (fun x y e => ?_) hnew
    · rcases hx with hm | hcx
      · rcases List.mem_cons.1 hm with he | hm
        · obtain rfl : x = a := by injection he
          rcases hkinds with h0 | h1 | h2
          · exact .inr (.inl (.root (.inr (hconst x ⟨c, hc, h0⟩))))
          · refine .inl fun ⟨d, hd⟩ => ?_
            rw [letGo_last hc h1, Heap.cell?_write_same hc] at hd
            cases hd
          · refine .inr (.inr ?_)
            simp only [suspect, hc]
            rw [ite_eq_right (by omega)]
            exact List.mem_cons_self
        · exact .inr (.inl (hrest x hm))
      · exact .inr (.inl (.root (.inr (hconst x hcx))))
    · by_cases hl : Live (Builds.letGo h (.ref a)).1 x
      · exact .inl (sh.edge_of_live e hl)
      · -- Only the object that this frees is gone, and what it held is to release next.
        obtain ⟨d, hd, hm⟩ := e
        rcases hkinds with h0 | h1 | h2
        · rw [letGo_constant hc h0] at hl; exact absurd ⟨d, hd⟩ hl
        · by_cases hxa : x = a
          · subst hxa
            rw [hc] at hd; cases hd
            refine .inr (.root (.inl (List.mem_append_left _ ?_)))
            rw [letGo_last hc h1]; exact hm
          · rw [letGo_last hc h1] at hl
            exact absurd ⟨d, (Heap.cell?_write_ne hxa _).trans hd⟩ hl
        · rw [letGo_more hc h2] at hl
          by_cases hxa : x = a
          · subst hxa; exact absurd ⟨_, Heap.cell?_write_same hc _⟩ hl
          · exact absurd ⟨d, (Heap.cell?_write_ne hxa _).trans hd⟩ hl

/-! ## Only what threads may share -/

/-- What a mark must say for a collection to look at marked objects alone: what a marked object
holds is marked, and every cycle has a marked object. A handle is marked, with what it reaches, and
a cycle goes through a handle (cycles.through-shared-values). -/
structure Marks (h : Heap) (M : Nat → Prop) : Prop where
  closed : ∀ x y, M x → Edge h x y → M y
  cycles : ∀ x, Chain h x x → ∃ m, M m ∧ Path h m x

theorem Marks.path {M : Nat → Prop} (m : Marks h M) (p : Path h a b) : M a → M b := by
  induction p with
  | refl => exact id
  | tail _ e ih => exact fun ha => m.closed _ _ (ih ha) e

/-- **A release that leaves an unmarked object referenced adds no candidate and misses nothing**:
something that the program holds still reaches that object. -/
theorem Suspected.letGo_unmarked {M : Nat → Prop} (s : Suspected h (.ref a :: ws) C)
    (r : Right h (.ref a :: ws)) (m : Marks (Builds.letGo h (.ref a)).1 M) (hM : ¬ M a) :
    Suspected (Builds.letGo h (.ref a)).1 ((Builds.letGo h (.ref a)).2 ++ ws) C := by
  have s' := s.letGo r
  obtain ⟨r', _⟩ := r.letGo
  intro x hl
  rcases s' x hl with hr | ⟨c, hc, p⟩
  · exact .inl hr
  · by_cases hca : c = a
    · subst hca
      by_cases hlc : Live (Builds.letGo h (.ref c)).1 c
      · refine .inl (Reached.path (Classical.byContradiction fun hn => ?_) p)
        obtain ⟨b, hb, _, q⟩ := r'.leak hlc hn
        obtain ⟨k, hk, q'⟩ := m.cycles b hb
        exact hM (m.path (q'.trans q) hk)
      · rcases p.head with rfl | ⟨y, e, _⟩
        · exact absurd hl hlc
        · exact absurd e.live hlc
    · refine .inr ⟨c, ?_, p⟩
      simp only [suspect] at hc
      split at hc
      · exact hc
      · split at hc
        · exact hc
        · exact (List.mem_cons.1 hc).resolve_left hca

end Counts

end Stilt
