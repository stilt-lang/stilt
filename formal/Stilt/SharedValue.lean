import Stilt.Cells

/-!
# One value behind many handles

`Shared<T>` is the language's only mutable state with a common identity: a change made through
one handle is seen through every copy of it (values.shared). A handle is a number, and copying
it copies the number, so this file proves that a store of cells keeps the promise:

- what a `when` writes through a handle is what the next `when` on any copy of it takes
  (`seen_by_all`);
- it changes no other value (`put_other`), even one of the same type that is equal to it;
- a new handle reaches a new value, and leaves every handle its own (`new_apart`).

`Stilt.Modes` and `Stilt.InPlace` prove the other half, that every other value is a copy that no
one else can change.
-/

namespace Stilt

/-- The cells of a type after `f` on the `k`-th cell of a type. -/
theorem Cell.filter_modifyOf {u u' : Ty} {f : Cell → Cell} (hf : ∀ c, (f c).type = c.type) :
    ∀ (cs : List Cell) (k : Nat), (Cell.modifyOf u f cs k).filter (fun c => c.type = u') =
      if u' = u then (cs.filter fun c => c.type = u').modify k f
      else cs.filter fun c => c.type = u'
  | [], k => by simp [Cell.modifyOf]
  | c :: cs, k => by
      by_cases hc : c.type = u
      · cases k with
        | zero =>
            by_cases hu : u' = u
            · subst hu; simp [Cell.modifyOf, hc, hf]
            · have : ¬u = u' := fun h => hu h.symm
              simp [Cell.modifyOf, hc, hf, hu, this]
        | succ k =>
            by_cases hu : u' = u
            · subst hu
              simp [Cell.modifyOf, hc, Cell.filter_modifyOf hf cs k]
            · have : ¬u = u' := fun h => hu h.symm
              simp [Cell.modifyOf, hc, hu, this, Cell.filter_modifyOf hf cs k]
      · by_cases hu : u' = u
        · subst hu
          simp [Cell.modifyOf, hc, Cell.filter_modifyOf hf cs k]
        · by_cases hc' : c.type = u'
          · simp [Cell.modifyOf, hu, hc', Cell.filter_modifyOf hf cs k]
          · simp [Cell.modifyOf, hc, hu, hc', Cell.filter_modifyOf hf cs k]

/-- A handle's cell after a write through a handle: the value written when they are one handle,
and what it was otherwise. -/
theorem World.cell?_put (w : World) (h h' : Ty × Nat) (v : Value) (held : Bool) :
    (w.put h v held).cell? h'.1 h'.2 =
      if h' = h then (w.cell? h.1 h.2).map fun c => { c with value := v, held }
      else w.cell? h'.1 h'.2 := by
  obtain ⟨u, k⟩ := h
  obtain ⟨u', k'⟩ := h'
  simp only [World.put, World.modify, World.cell?, World.cellsOf]
  rw [Cell.filter_modifyOf (f := fun c => { c with value := v, held }) (fun _ => rfl)]
  by_cases hu : u' = u
  · subst hu
    simp only [ite_true, List.getElem?_modify, Prod.mk.injEq, true_and]
    by_cases hk : k = k'
    · subst hk; simp
    · have : ¬k' = k := fun h => hk h.symm
      simp [hk, this]
  · simp [hu]

/-- A write through one handle changes no other cell: neither a value of another type, nor one
of its type that is equal to it (values.shared). -/
theorem World.put_other {w : World} {h h' : Ty × Nat} (hne : h' ≠ h) (v : Value) (held : Bool) :
    (w.put h v held).cell? h'.1 h'.2 = w.cell? h'.1 h'.2 := by
  rw [World.cell?_put, ite_eq_right hne]

/-- What a `when` puts in a value and lets go of is what the next `when` takes from it, through
that handle or any copy of it, which is the same `h` (values.shared).

Missing from values.shared: that it is the only shared state, its tier, and that a module that
doesn't import `std.sync` can't name it. -/
theorem World.seen_by_all {w : World} {h : Ty × Nat} (there : (w.cell? h.1 h.2).isSome)
    (v : Value) : ∃ w', (w.put h v false).take [h] = .ok ([v], w') := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp there
  have : (w.put h v false).cell? h.1 h.2 = some { c with value := v, held := false } := by
    rw [World.cell?_put, ite_eq_left rfl, hc]
    rfl
  simp [World.take, this]

/-- `Shared.new(v)` gives a handle that no handle before it equals, on a value of its own: the
new handle reaches `v`, and every handle that reached a cell reaches the same one
(shared.std-sync). -/
theorem World.new_apart (w : World) (u : Ty) (v : Value) :
    let h : Ty × Nat := (u, (w.cellsOf u).length)
    w.cell? h.1 h.2 = none ∧ (w.push u v).cell? h.1 h.2 = some ⟨u, v, false⟩ ∧
      ∀ h' : Ty × Nat, (w.cell? h'.1 h'.2).isSome →
        h' ≠ h ∧ (w.push u v).cell? h'.1 h'.2 = w.cell? h'.1 h'.2 := by
  refine ⟨by simp [World.cell?], by simp [World.cell?, World.cellsOf, World.push], ?_⟩
  rintro ⟨u', k⟩ there
  have hk : k < (w.cellsOf u').length := by simpa [World.cell?] using there
  refine ⟨fun e => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at e
    rw [e.1, e.2] at hk
    omega
  · simp only [World.cell?, World.cellsOf, World.push, List.filter_append] at hk ⊢
    exact List.getElem?_append_left hk

/-- Two values made equal stay two: a write through one handle isn't seen through the other. A
language that compared shared values by what they hold would confuse them. -/
example :
    let w := (({} : World).push .i64 (.int 1)).push .i64 (.int 1)
    let w' := w.put (.i64, 0) (.int 5) false
    (w'.cell? .i64 0).map Cell.value = some (.int 5) ∧
      (w'.cell? .i64 1).map Cell.value = some (.int 1) := by
  simp [World.push, World.put, World.modify, Cell.modifyOf, World.cell?, World.cellsOf]

end Stilt
