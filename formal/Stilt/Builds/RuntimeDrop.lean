import Stilt.Builds.Threaded

/-!
# The runtime's release, while objects wait

A release makes no object and changes the elements of none (`release_leaves`). So the runtime may
release a reference while other objects wait to be freed: no object that is there refers to them,
and it leaves them as they are (`runtimeDrop_heap`, `runtimeDrop_dead`).
-/

namespace Stilt

namespace Builds

/-! ## What a release leaves of a heap -/

theorem letGo_length (h : Heap) (w : Word) : (letGo h w).1.length = h.length := by
  cases w with
  | num n => rfl
  | ref a =>
    rw [letGo]
    split
    · rfl
    · split
      · rfl
      · split <;> exact List.length_set

theorem letGo_cell {h : Heap} {w : Word} {i : Nat} {c' : Cell}
    (hc : (letGo h w).1.cell? i = some c') : ∃ c, h.cell? i = some c ∧ c'.items = c.items := by
  cases w with
  | num n => exact ⟨c', hc, rfl⟩
  | ref a =>
    rw [letGo] at hc
    split at hc
    · exact ⟨c', hc, rfl⟩
    · rename_i c ha
      split at hc
      · exact ⟨c', hc, rfl⟩
      · by_cases he : i = a
        · subst he
          split at hc <;> rw [Heap.cell?_write_same ha] at hc
          · cases hc
          · cases hc; exact ⟨c, ha, rfl⟩
        · split at hc <;> rw [Heap.cell?_write_ne he] at hc <;> exact ⟨c', hc, rfl⟩

/-- A release makes no list, and changes the elements of none. -/
theorem release_leaves (ws : List Word) (h : Heap) : (release h ws).length = h.length ∧
    ∀ {i : Nat} {c' : Cell}, (release h ws).cell? i = some c' →
      ∃ c, h.cell? i = some c ∧ c'.items = c.items := by
  induction hn : ws.length + h.size using Nat.strongRecOn generalizing h ws with
  | ind n ih =>
    cases ws with
    | nil => rw [release_nil]; exact ⟨rfl, fun hc => ⟨_, hc, rfl⟩⟩
    | cons w ws =>
      have hs := letGo_size h w
      obtain ⟨h1, h2⟩ := ih _ (by subst hn; simp; omega) ((letGo h w).2 ++ ws) (letGo h w).1 rfl
      rw [release_cons]
      refine ⟨h1.trans (letGo_length h w), fun hc => ?_⟩
      obtain ⟨c, hc, he⟩ := h2 hc
      obtain ⟨c₀, hc₀, he₀⟩ := letGo_cell hc
      exact ⟨c₀, hc₀, he.trans he₀⟩

theorem Heap.ext {h h' : Heap} (hl : h.length = h'.length) (hc : ∀ i, h.cell? i = h'.cell? i) :
    h = h' := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := hc i
  simpa [Heap.cell?, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-! ## The runtime, while objects wait -/

/-- `stilt_rt_drop(a)`: the runtime's own release of a reference to the object at `a`, which looks
at no object that waits. -/
def runtimeDrop (m : Memory) (a : Nat) : Memory :=
  m.mapIdx fun i b => match b with
    | .live _ => match (release m.heap [.ref a]).cell? i with
      | some c => .live c
      | none => .free
    | b => b

theorem runtimeDrop_at (m : Memory) (a i : Nat) : (runtimeDrop m a)[i]? = (m[i]?).map fun
    | .live _ => match (release m.heap [.ref a]).cell? i with
      | some c => .live c
      | none => .free
    | b => b := by
  simp only [runtimeDrop, List.getElem?_mapIdx]

theorem runtimeDrop_heap (m : Memory) (a : Nat) :
    Memory.heap (runtimeDrop m a) = release m.heap [.ref a] := by
  obtain ⟨hl, hc⟩ := release_leaves [.ref a] m.heap
  refine Heap.ext (by rw [hl]; simp [Memory.heap, runtimeDrop]) fun i => ?_
  rw [Memory.cell?_heap, runtimeDrop_at]
  have gone : m.heap.cell? i = none → (release m.heap [.ref a]).cell? i = none := by
    intro hn
    cases hr : (release m.heap [.ref a]).cell? i with
    | none => rfl
    | some c => obtain ⟨_, h, _⟩ := hc hr; rw [hn] at h; cases h
  rw [Memory.cell?_heap] at gone
  cases hb : m[i]? with
  | none => rw [hb] at gone; exact (gone rfl).symm
  | some b =>
    rw [hb] at gone
    cases b with
    | live c =>
      simp only [Option.map_some, Option.bind_some]
      cases (release m.heap [.ref a]).cell? i <;> rfl
    | dead l is => exact (gone rfl).symm
    | free => exact (gone rfl).symm

theorem runtimeDrop_dead (m : Memory) (a i : Nat) (l : Option Nat) (is : List Word) :
    (runtimeDrop m a)[i]? = some (.dead l is) ↔ m[i]? = some (.dead l is) := by
  rw [runtimeDrop_at]
  cases hb : m[i]? with
  | none => simp
  | some b =>
    cases b with
    | live c =>
      simp only [Option.map_some, Option.some.injEq]
      cases (release m.heap [.ref a]).cell? i <;> simp
    | dead l' is' => simp
    | free => simp

theorem busy_le_of {m m' : Memory} (hl : m'.length = m.length)
    (h : ∀ i : Nat, m[i]? = some Block.free → m'[i]? = some Block.free) : m'.busy ≤ m.busy := by
  induction m generalizing m' with
  | nil =>
    cases m' with
    | nil => exact Nat.le_refl _
    | cons => simp at hl
  | cons b m ih =>
    cases m' with
    | nil => simp at hl
    | cons b' m' =>
      have := ih (m' := m') (by simpa using hl) fun i hi => by
        simpa using h (i + 1) (by simpa using hi)
      simp only [Memory.busy, List.map_cons, List.sum_cons] at this ⊢
      have h0 := h 0
      have : b'.busy ≤ b.busy := by
        cases b with
        | free => have := h0 rfl; simp at this; subst this; exact Nat.le_refl _
        | _ => cases b' <;> simp [Block.busy]
      omega

theorem runtimeDrop_busy (m : Memory) (a : Nat) : Memory.busy (runtimeDrop m a) ≤ m.busy :=
  busy_le_of (by simp [runtimeDrop]) fun i hi => by rw [runtimeDrop_at, hi]; rfl

end Builds

end Stilt
