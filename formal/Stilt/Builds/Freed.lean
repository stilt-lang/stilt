import Stilt.Builds.FreedSteps

/-!
# What a release frees itself, and what it leaves to the runtime

`freed_release`: when each layout names every field that holds an object (`Laid`), the loop of
`FreedSteps.lean` leaves the heap that `release` does, whichever objects are the program's,
shared by threads or large. The examples run one release with each choice of these, and one with a
layout that misses a field, which leaves an object that is never freed.
-/

namespace Stilt

namespace Builds

theorem Shrinks.bury {m : Memory} {o : Nat} : Shrinks m (m.set o .free) := by
  intro a items hh
  by_cases he : o = a
  · subst he
    rcases hh with ⟨_, h, _⟩ | ⟨_, h⟩ <;> · rw [List.getElem?_set] at h; simp at h
  · unfold HasFields at hh ⊢; rwa [set_other he] at hh

/-- The loop, from a state where the elements of the objects that wait are to release. -/
theorem Waiting.freed {k : Kinds} {ps : List Pair} (n : Nat) :
    ∀ {m : Memory} {next : Option Nat} {as : List Nat} {ws : List Word} {vs : List Val},
      m.busy ≤ n → ws.length = vs.length → Waiting m next [] as ws → Laid k m → Ours k.mine m →
      Good m.heap (ws.zip vs ++ ps) → ∃ m', Builds.freed k n m next = some m' ∧
        m'.heap = release m.heap ws ∧ ∀ (a : Nat) l is, m'[a]? ≠ some (.dead l is) := by
  induction n with
  | zero =>
    intro m next as ws vs hn _ hw _ _ _
    cases hw.waits with
    | nil =>
      refine ⟨m, by simp [Builds.freed], (release_nil _).symm, fun a l is hd => ?_⟩
      simpa using hw.only a l is hd
    | cons ha _ =>
      have := Memory.busy_set (b' := .free) ha
      simp only [Block.busy] at this
      omega
  | succ n ih =>
    intro m next as ws vs hn hl hw laid ours g
    obtain ⟨waits, _, once, only⟩ := hw
    cases waits with
    | nil =>
      refine ⟨m, by simp [Builds.freed], (release_nil _).symm, fun a l is hd => ?_⟩
      simpa using only a l is hd
    | @cons o next items as ws ha hs =>
      have hw : Waiting m next [o] as ws := ⟨hs, fun a hm => by
        obtain rfl := List.mem_singleton.1 hm; exact ⟨_, _, ha⟩, by simpa using once,
        fun a l is hd => by simpa using only a l is hd⟩
      have hvs : vs = vs.take items.length ++ vs.drop items.length :=
        (List.take_append_drop _ _).symm
      simp only [List.length_append] at hl
      have hl₁ : items.length = (vs.take items.length).length := by simp; omega
      have hl₂ : ws.length = (vs.drop items.length).length := by simp; omega
      rw [hvs, List.zip_append hl₁, List.append_assoc] at g
      by_cases hlarge : k.large o = true
      · -- The runtime frees it.
        obtain ⟨hh, hfree, hb⟩ := large_turn ha
        have hto : turn k m next o items =
            some (runtimeDrop (m.set o (.live ⟨1, items⟩)) o, next) := by
          unfold turn; rw [ite_eq_left hlarge]
        obtain ⟨g', _⟩ := g.release
        rw [zip_fst hl₁, ← hh] at g'
        have hoff : ∀ {a l is}, a ≠ o → m[a]? = some (.dead l is) →
            (runtimeDrop (m.set o (.live ⟨1, items⟩)) o)[a]? = some (.dead l is) := fun hne hd =>
          (runtimeDrop_dead ..).2 ((set_other (Ne.symm hne) _).trans hd)
        have hon : ∀ {a l is}, (runtimeDrop (m.set o (.live ⟨1, items⟩)) o)[a]? =
            some (.dead l is) → a ≠ o ∧ m[a]? = some (.dead l is) := by
          intro a l is hd
          have hd := (runtimeDrop_dead ..).1 hd
          by_cases he : o = a
          · subst he; rw [set_same ha] at hd; cases hd
          · rw [set_other he] at hd; exact ⟨Ne.symm he, hd⟩
        have hnot : o ∉ as := (List.nodup_cons.1 (by simpa using once)).1
        have hw₂ : Waiting (runtimeDrop (m.set o (.live ⟨1, items⟩)) o) next [] as ws := by
          refine ⟨hs.mono fun a hm => ?_, by simp, (List.nodup_cons.1 (by simpa using once)).2,
            fun a l is hd => ?_⟩
          · obtain ⟨l, is, hd⟩ := hs.dead a hm
            exact (hoff (fun he => hnot (he ▸ hm)) hd).trans hd.symm
          · obtain ⟨hne, hd⟩ := hon hd
            have := only a l is hd
            simpa [hne] using this
        have hshr : Shrinks m (m.set o (.live ⟨1, items⟩)) := by
          intro a is hh
          by_cases he : o = a
          · subst he
            unfold HasFields at hh
            rw [set_same ha] at hh
            rcases hh with ⟨_, h, rfl⟩ | ⟨_, h⟩ <;> cases h
            exact .inr ⟨_, ha⟩
          · unfold HasFields at hh ⊢; rwa [set_other he] at hh
        obtain ⟨m', h₂, hr₂, hd⟩ := ih (by omega) hl₂ hw₂
          (fun a is hh => laid a is (hshr _ _ (Shrinks.runtime _ _ _ _ hh)))
          ((ours.set (.inr (by simp))).runtime o) g'
        refine ⟨m', ?_, by rw [hr₂, hh, ← release_append], hd⟩
        simp only [Builds.freed, ha, hto, Option.bind_some, h₂]
      · -- Its layout names its fields.
        have hn' := laid o items (.inr ⟨_, ha⟩) (ours o _ _ ha) (by simpa using hlarge)
        obtain ⟨us', hlen', g'⟩ := named_good hn' hl₁ g
        obtain ⟨m₁, next₁, as₁, ws₁, vs₁, h₁, hl₂, hw₁, g₁, hr, ho, hb, hshr⟩ :=
          hw.letGoAll (mine := k.mine) (shared := k.shared) _ hlen' hl₂ g'
        have ho := (ho o (by simp)).trans ha
        have hheap : Memory.heap (m₁.set o .free) = m₁.heap := by
          rw [Memory.heap_set]; exact heap_same ho
        have hnot : o ∉ as₁ := (List.nodup_cons.1 hw₁.once).1
        have hw₂ : Waiting (m₁.set o .free) next₁ [] as₁ ws₁ := by
          refine ⟨hw₁.waits.mono fun a hm => set_other (fun (he : o = a) => hnot (he ▸ hm)) _,
            by simp, (List.nodup_cons.1 hw₁.once).2, fun a l is hd => ?_⟩
          by_cases he : o = a
          · subst he; rw [set_same ho] at hd; cases hd
          · rw [set_other he] at hd
            have := hw₁.only a l is hd
            simpa [Ne.symm he] using this
        have hbusy := Memory.busy_set (b' := .free) ho
        simp only [Block.busy] at hbusy
        obtain ⟨m', h₂, hr₂, hd⟩ := ih (by omega) hl₂ hw₂
          (fun a is hh => laid a is (hshr _ _ (Shrinks.bury _ _ hh)))
          ((ours.letGoAll h₁).set (.inr (by simp))) (by rw [hheap]; exact g₁)
        refine ⟨m', ?_, by rw [hr₂, hheap, ← hr, named_release hn'], hd⟩
        have hto : turn k m next o items = some (m₁.set o .free, next₁) := by
          unfold turn
          rw [ite_eq_right hlarge, h₁, Option.bind_some]
          simp only [bury, ho, Option.map_some]
        simp only [Builds.freed, ha, hto, Option.bind_some, h₂]

/-- **What a release build frees is what a release frees** (builds.same-meaning). When the counts
are right and each layout names every field that holds an object, the loop ends, and reads no
object that waits or is given back. It leaves the heap that `release` does, whichever objects the
runtime took, so every other word that code holds stands for what it did, and no object is left
waiting. -/
theorem freed_release {k : Kinds} {h : Heap} {w : Word} {v : Val} {ps : List Pair}
    (g : Good h ((w, v) :: ps)) (laid : Laid k h.memory) : ∃ m, releaseBy k h.memory w = some m ∧
      m.heap = release h [w] ∧ Good m.heap ps ∧ Keeps h m.heap ps ∧
        ∀ (a : Nat) l is, m[a]? ≠ some (.dead l is) := by
  have hmem : ∀ (a : Nat) l is, h.memory[a]? ≠ some (.dead l is) := by
    intro a l is
    simp only [Heap.memory, List.getElem?_map]
    rcases h[a]? with _ | (_ | _) <;> simp
  have hw : Waiting h.memory none [] [] [] := ⟨.nil, by simp, by simp, fun a l is hd =>
    absurd hd (hmem a l is)⟩
  have ours : Ours k.mine h.memory := fun a l is hd => absurd hd (hmem a l is)
  obtain ⟨m₁, next, as, ws, vs, h₁, hl, hw₁, g₁, hr₁, _, hb, hs⟩ :=
    hw.letGoBy (mine := k.mine) (shared := k.shared) (w := w) (v := v) (vs := []) (ps := ps) rfl
      (by rw [Heap.memory_heap]; simpa using g)
  obtain ⟨m, h₂, hr, hd⟩ := Waiting.freed (k := k) h.memory.length
    (Nat.le_trans hb (Memory.busy_le _)) hl hw₁ (fun a is hh => laid a is (hs _ _ hh))
    (ours.letGoBy h₁) g₁
  have hr : m.heap = release h [w] := by rw [hr, ← hr₁, Heap.memory_heap]
  have := Good.release (rs := [(w, v)]) (ps := ps) g
  refine ⟨m, by simp only [releaseBy, h₁, Option.bind_some, h₂], hr, ?_, ?_, hd⟩ <;> rw [hr]
  · exact this.1
  · exact this.2

/-! ## Examples -/

section Needed

/-- Objects of two fields, a number and maybe an object, all the program's. -/
def pairs : Kinds where
  mine := fun _ => true
  shared := fun _ => false
  large := fun _ => false
  layout := fun _ => [false, true]

/-- Three objects, the last held by code too. -/
def three : Heap :=
  [some ⟨1, [.num 1, .ref 1]⟩, some ⟨1, [.num 2, .ref 2]⟩, some ⟨2, [.num 3, .num 0]⟩]

/-- The heap that a release leaves, whichever objects are the runtime's. -/
def left : Option Memory := some [.free, .free, .live ⟨1, [.num 3, .num 0]⟩]

example : releaseBy pairs three.memory (.ref 0) = left := by decide
example : releaseBy { pairs with mine := (· == 0) } three.memory (.ref 0) = left := by decide
example : releaseBy { pairs with mine := fun _ => false } three.memory (.ref 0) = left := by decide
example : releaseBy { pairs with large := (· == 1) } three.memory (.ref 0) = left := by decide
example : releaseBy { pairs with mine := (· == 0), shared := (· != 0) } three.memory (.ref 0) =
    left := by decide

-- A constant, whose count is 0, is neither freed nor counted.
example : releaseBy pairs (Heap.memory [some ⟨1, [.num 1, .ref 1]⟩, some ⟨0, [.num 2, .num 0]⟩])
    (.ref 0) = some [.free, .live ⟨0, [.num 2, .num 0]⟩] := by decide

-- A layout that leaves out a field that holds an object: the object is never freed.
example : releaseBy { pairs with layout := fun _ => [false, false] } three.memory (.ref 0) =
    some [.free, .live ⟨1, [.num 2, .ref 2]⟩, .live ⟨2, [.num 3, .num 0]⟩] := by decide

end Needed

end Builds

end Stilt
