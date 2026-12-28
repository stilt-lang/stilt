import Stilt.Tasks.Order

/-!
# Each thread has a name of its own

A thread names the tasks it starts by its own name and their number, so no two threads of a run
have one name, and an `await` finds the task that its handle names.
-/

namespace Stilt

namespace Order

variable {S C V : Type}

/-- Two threads whose names differ, and neither of which can come to give the other's name, or
one that the other's tasks have, to a task of its own. -/
def Apart (t u : Thread S V) : Prop :=
  t.id ≠ u.id ∧ (∀ k, t.spawned ≤ k → ¬ (t.id ++ [k]) <+: u.id) ∧
    ∀ k, u.spawned ≤ k → ¬ (u.id ++ [k]) <+: t.id

/-- Every two threads are apart. -/
def Named (ts : List (Thread S V)) : Prop := ts.Pairwise Apart

theorem Apart.symm {t u : Thread S V} (h : Apart t u) : Apart u t := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- A thread with the same name that has started as many tasks or more is apart from the same. -/
theorem Apart.of_le {t t' u : Thread S V} (h : Apart t u) (hi : t'.id = t.id)
    (hn : t.spawned ≤ t'.spawned) : Apart t' u :=
  ⟨hi ▸ h.1, fun k hk => hi ▸ h.2.1 k (Nat.le_trans hn hk), fun k hk => hi ▸ h.2.2 k hk⟩

/-- The task that a thread starts is apart from every thread that the thread is apart from. -/
theorem Apart.child {t u : Thread S V} (h : Apart t u) (c : Code S V) (x : List String) :
    Apart (⟨t.id ++ [t.spawned], 0, c, x⟩ : Thread S V) u := by
  have hp := h.2.1 _ (Nat.le_refl _)
  refine ⟨fun he => hp (he ▸ List.prefix_refl _), fun k _ hk => hp ?_, fun k hk hu => ?_⟩
  · exact (List.prefix_append _ _).trans hk
  · rcases List.prefix_concat_iff.1 hu with he | hu
    · exact h.1 (List.append_inj_left' he rfl).symm
    · exact h.2.2 k hk hu

/-- The task that a thread starts is apart from the thread. -/
theorem Apart.parent (t : Thread S V) (c c' : Code S V) (x x' : List String) :
    Apart (⟨t.id ++ [t.spawned], 0, c, x⟩ : Thread S V) ⟨t.id, t.spawned + 1, c', x'⟩ := by
  refine ⟨fun he => ?_, fun k _ hk => ?_, fun k hk hu => ?_⟩
  · simpa using congrArg List.length he
  · have := hk.length_le; simp at this; omega
  · have he := hu.eq_of_length (by simp)
    have := List.append_inj_right' he rfl
    simp only [List.cons.injEq, and_true] at this
    simp only at hk; omega

/-- What stands in a thread's place after its step is apart from what the thread is apart from,
and its threads are apart from one another. -/
theorem Lang.step_apart {L : Lang S C V} {before new : List (Thread S V)} {t : Thread S V}
    {w w' : World C} {st : Option Nat} (h : L.step before t w = some (new, w', st)) :
    Named new ∧ ∀ u, Apart t u → ∀ t' ∈ new, Apart t' u := by
  have one : ∀ {t' : Thread S V}, t'.id = t.id → t'.spawned = t.spawned →
      Named [t'] ∧ ∀ u, Apart t u → ∀ t'' ∈ [t'], Apart t'' u := fun hi hn =>
    ⟨List.pairwise_singleton _ _, fun u hu t'' hm => by
      cases List.mem_singleton.1 hm; exact hu.of_le hi (Nat.le_of_eq hn.symm)⟩
  unfold Lang.step at h
  split at h
  · cases h
  · split at h
    · cases h; exact one rfl rfl
    · split at h <;> cases h; exact one rfl rfl
    · split at h <;> cases h; exact one rfl rfl
    · cases h
      refine ⟨List.pairwise_cons.2 ⟨fun u hu => ?_, List.pairwise_singleton _ _⟩,
        fun u hu t' hm => ?_⟩
      · cases List.mem_singleton.1 hu; exact Apart.parent ..
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact hu.child ..
        · cases List.mem_singleton.1 hm; exact hu.of_le rfl (Nat.le_succ _)
    · obtain ⟨v, _, he⟩ := Option.map_eq_some_iff.1 h; cases he; exact one rfl rfl
    · cases h; exact one rfl rfl
    · split at h <;> cases h; exact one rfl rfl

theorem named_replace {b new a : List (Thread S V)} {t : Thread S V} (h : Named (b ++ t :: a))
    (hn : Named new) (hs : ∀ u, Apart t u → ∀ t' ∈ new, Apart t' u) : Named (b ++ new ++ a) := by
  obtain ⟨hb, hta, hbt⟩ := List.pairwise_append.1 h
  obtain ⟨ht, ha⟩ := List.pairwise_cons.1 hta
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hb, hn, fun u hu t' ht' => ?_⟩, ha,
    fun u hu v hv => ?_⟩
  · exact (hs u (hbt u hu t List.mem_cons_self).symm t' ht').symm
  · rcases List.mem_append.1 hu with hu | hu
    · exact hbt u hu v (List.mem_cons_of_mem _ hv)
    · exact hs v (ht v hv) u hu

/-- A name's value stays what it is when a thread that hasn't ended takes a step. -/
theorem value?_replace {b new m : List (Thread S V)} {t : Thread S V} {i : Id} {v : V}
    (hv : value? (b ++ t :: m) i = some v) (ho : t.over = false) (hn : Named (b ++ new ++ m)) :
    value? (b ++ new ++ m) i = some v := by
  unfold value? at hv ⊢
  obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.1 hv
  rw [List.find?_append] at hu
  rw [List.append_assoc, List.find?_append]
  cases hb : b.find? (·.id == i) with
  | some u' => rw [hb] at hu; cases hu; exact hc
  | none =>
    rw [hb, Option.none_or, List.find?_cons] at hu
    split at hu
    · -- The task would be the thread itself, which hasn't ended.
      cases hu
      revert hc ho
      unfold Thread.over
      cases t.code <;> simp
    · have him : u.id = i := by simpa using List.find?_some hu
      have hnew : new.find? (·.id == i) = none := by
        refine List.find?_eq_none.2 fun t' ht' he => ?_
        have he : t'.id = i := by simpa using he
        exact ((List.pairwise_append.1 hn).2.2 t' (List.mem_append.2 (.inr ht')) u
          (List.mem_of_find?_eq_some hu)).1 (he.trans him.symm)
      rw [Option.none_or, List.find?_append, hnew, Option.none_or, hu]
      exact hc

end Order

end Stilt
