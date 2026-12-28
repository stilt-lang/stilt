import Stilt.Counts.Registers

/-!
# Each operation, in both runs

For each operation of a memory: over values and over a sound counted heap it gives results that
agree (`Same`), and the heap is sound after it. An index out of range is a panic in both, an
operation on a value of another kind is stuck in both, and none is a fault.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put slot?)

variable {m : Mem} {σ : List Val} {ps as : List Pair} {x w : Word} {u v : Val} {vs : List Val}

theorem Mem.items_ref {a : Nat} {c : Cell} (hc : m.heap.cell? a = some c) (ha : a ∉ m.handles) :
    m.items (.ref a) = .ok c.items := by simp [Mem.items, hc, ha]

/-- A word that stands for no node is stuck where a node is asked for, in both runs. -/
theorem stands_cases (hs : Stands m.heap m.handles x v) :
    (∃ vs a c, v = .node vs ∧ x = .ref a ∧ a ∉ m.handles ∧ m.heap.cell? a = some c ∧
      c.items.length = vs.length) ∨
    m.items x = .error .stuck ∧ m.own x = .error .stuck ∧ v.items = .error .stuck := by
  cases hs with
  | num n => exact .inr ⟨rfl, rfl, rfl⟩
  | node ha hc hlen _ => exact .inl ⟨_, _, _, rfl, rfl, ha, hc, hlen⟩
  | handle hk hl =>
    obtain ⟨c, hc⟩ := hl
    have hm := List.mem_of_getElem? hk
    exact .inr ⟨by simp [Mem.items, hc, hm], by simp [Mem.own, hc, hm], rfl⟩

theorem rebuild_same (s : Sound m σ ((x, v) :: (as ++ ps))) :
    Same (Hand ps) (counted.rebuild m x (words as)) (byValue.rebuild σ v (vals as)) := by
  obtain ⟨m', w', h', _, s'⟩ := s.rebuild
  have h₁ : counted.rebuild m x (words as) = .ok (m', w') := h'
  rw [h₁]; exact s'

theorem part_same (s : Sound m σ ps) (hs : Stands m.heap m.handles x v) (i : Int64) :
    Same (Hand ps) (counted.part m x i) (byValue.part σ v i) := by
  rcases stands_cases hs with ⟨vs, a, c, rfl, rfl, ha, hc, hlen⟩ | ⟨h₁, _, h₃⟩
  · simp only [counted, byValue, Mem.items_ref hc ha, Val.items]
    change Same _ (match slot? i c.items.length with | some k => _ | none => _)
      (match slot? i vs.length with | some k => _ | none => _)
    rw [hlen]
    cases hk : slot? i vs.length with
    | none => exact .panic
    | some k =>
      have hk := Builds.slot?_lt hk
      cases hs with
      | node _ hc' _ hall =>
        rw [hc] at hc'; cases hc'
        obtain ⟨m', h', s', _⟩ := s.dup (hall k hk)
        simp only [h']; exact s'
  · simp only [counted, byValue, h₁, h₃]; exact .stuck

theorem len_same (hs : Stands m.heap m.handles x v) :
    Same (fun n n' => n = n') (counted.len m x) (byValue.len σ v) := by
  rcases stands_cases hs with ⟨vs, a, c, rfl, rfl, ha, hc, hlen⟩ | ⟨h₁, _, h₃⟩
  · simp only [counted, byValue, Mem.items_ref hc ha, Val.items]
    change Same _ (lenOf c.items.length) (lenOf vs.length)
    rw [hlen]
    unfold lenOf
    split
    · exact rfl
    · exact .panic
  · simp only [counted, byValue, h₁, h₃]; exact .stuck

theorem swap_same (s : Sound m σ ((w, u) :: ps)) (hx : (x, v) ∈ ps) :
    Same (Hand ps) (counted.swap m x w) (byValue.swap σ v u) := by
  have hs := s.stands _ (List.mem_cons_of_mem _ hx)
  cases hs with
  | num n => exact .stuck
  | node ha hc => simp only [counted, byValue, Mem.swap, hc, ha, ite_false]; exact .stuck
  | handle hk hl =>
    obtain ⟨m', w', h', _, s'⟩ := s.swap hx
    have h₁ : ∀ x r, m.swap x w = r → counted.swap m x w = r := fun _ _ h => h
    rw [h₁ _ _ h']; exact s'

theorem own_same (s : Sound m σ ((x, v) :: ps)) :
    Same (Hand ps) (counted.own m x) (byValue.own σ v) := by
  rcases stands_cases (s.stands (x, v) (by simp)) with ⟨vs, a, c, rfl, rfl, _⟩ | ⟨_, h₂, h₃⟩
  · obtain ⟨m₁, b, h₁, _, s₁, _⟩ := s.own
    have h₁' : counted.own m (.ref a) = .ok (m₁, .ref b) := h₁
    rw [h₁']; exact s₁
  · have h₂' : counted.own m x = .error .stuck := h₂
    simp only [h₂', byValue, h₃]; exact .stuck

/-- Setting an element puts one word in the place of another. -/
theorem set_count (xs : List Word) (k : Nat) (hk : k < xs.length) (w : Word) (b : Nat) :
    (xs.set k w).count (.ref b) + [xs.getD k default].count (.ref b) =
      xs.count (.ref b) + [w].count (.ref b) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, List.count_cons, List.count_nil]
      omega
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.set_cons_succ, List.getD_cons_succ, List.count_cons (a := .ref b) (b := y)]
      omega

/-- **A write to a part** changes one value in both runs: over the heap, in place when nothing else
holds the object, and in a copy otherwise. -/
theorem set_same (s : Sound m σ ((w, u) :: (x, v) :: ps)) (i : Int64) :
    Same (Hand ps) (counted.set m x i w) (byValue.set σ v i u) := by
  rcases stands_cases (s.stands (x, v) (by simp)) with
    ⟨vs, a, c, rfl, rfl, ha, hc, hlen⟩ | ⟨h₁, _, h₃⟩
  · simp only [counted, byValue, Mem.items_ref hc ha, Val.items]
    change Same _ (match slot? i c.items.length with | some k => _ | none => _)
      (match slot? i vs.length with | some k => _ | none => _)
    rw [hlen]
    cases hk : slot? i vs.length with
    | none => exact .panic
    | some k =>
      have hk := Builds.slot?_lt hk
      obtain ⟨m₁, b, h₁, _, s₁, d, hd, h1⟩ := (s.perm (List.Perm.swap _ _ _)).own
      obtain ⟨b', d', he, _, hd', hlen', hw, hv, hs⟩ := (s₁.stands _ List.mem_cons_self).items
      injection he with he; subst he
      rw [hd] at hd'; cases hd'
      have hkd : k < d.items.length := by omega
      have hget : (d.items.zip vs)[k]'(by rw [List.length_zip]; omega) =
          (d.items.getD k default, vs.getD k default) := by
        rw [List.getElem_zip, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkd, List.getElem?_eq_getElem hk]; rfl
      obtain ⟨m₂, h₂, _, s₂⟩ := s₁.edit (is := [(w, u)]) (ps := ps)
        (f := fun ws => (ws.set k w, [ws.getD k default])) (new := (d.items.zip vs).set k (w, u))
        (out := [(d.items.getD k default, vs.getD k default)]) hd h1
        (by simp only [words, List.map_set, List.map_cons, List.map_nil]
            rw [show List.map (·.1) (d.items.zip vs) = d.items from hw])
        (fun b => by
          simp only [words, List.map_set, List.map_cons, List.map_nil]
          rw [show List.map (·.1) (d.items.zip vs) = d.items from hw]
          exact set_count d.items k hkd w b)
        (fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · rcases List.mem_or_eq_of_mem_set hp with hp | rfl
            · exact hs p hp
            · exact s₁.stands _ (by simp)
          · rw [List.mem_singleton.1 hp, ← hget]
            exact hs _ (List.getElem_mem _))
      simp only [h₁]
      change Same (Hand ps) (m₁.edit (.ref b) (fun ws => (ws.set k w, [ws.getD k default])) >>=
        fun m => pure (m, Word.ref b)) _
      rw [h₂]
      have hvn : vals ((d.items.zip vs).set k (w, u)) = vs.set k u := by
        simp only [vals, List.map_set]
        rw [show List.map (·.2) (d.items.zip vs) = vs from hv]
      rw [hvn] at s₂
      exact s₂
  · simp only [counted, byValue, h₁, h₃]; exact .stuck

theorem push_same (s : Sound m σ ((w, u) :: (x, v) :: ps)) :
    Same (Hand ps) (counted.push m x w) (byValue.push σ v u) := by
  rcases stands_cases (s.stands (x, v) (by simp)) with
    ⟨vs, a, c, rfl, rfl, ha, hc, hlen⟩ | ⟨_, h₂, h₃⟩
  · obtain ⟨m₁, b, h₁, _, s₁, d, hd, h1⟩ := (s.perm (List.Perm.swap _ _ _)).own
    obtain ⟨b', d', he, _, hd', _, hw, hv, hs⟩ := (s₁.stands _ List.mem_cons_self).items
    injection he with he; subst he
    rw [hd] at hd'; cases hd'
    obtain ⟨m₂, h₂, _, s₂⟩ := s₁.edit (is := [(w, u)]) (ps := ps)
      (f := fun ws => (ws ++ [w], [])) (new := d.items.zip vs ++ [(w, u)]) (out := []) hd h1
      (by simp only [words, List.map_append, List.map_cons, List.map_nil]
          rw [show List.map (·.1) (d.items.zip vs) = d.items from hw])
      (fun b => by
        simp only [words, List.map_append, List.map_cons, List.map_nil, List.count_append,
          List.count_nil, Nat.add_zero]
        rw [show List.map (·.1) (d.items.zip vs) = d.items from hw])
      (fun p hp => by
        simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with hp | rfl
        · exact hs p hp
        · exact s₁.stands _ (by simp))
    simp only [counted, byValue, Val.items, h₁]
    change Same (Hand ps) (m₁.edit (.ref b) (fun ws => (ws ++ [w], [])) >>=
      fun m => pure (m, Word.ref b)) _
    rw [h₂]
    have hvn : vals (d.items.zip vs ++ [(w, u)]) = vs ++ [u] := by
      simp only [vals, List.map_append, List.map_cons, List.map_nil]
      rw [show List.map (·.2) (d.items.zip vs) = vs from hv]
    rw [hvn] at s₂
    exact s₂
  · simp only [counted, byValue, h₂, h₃]; exact .stuck

end Counts

end Stilt
