import Stilt.Counts.Registers

/-!
# Values read whole, and made whole

An operation on strings, a comparison and what an interpolation shows read the values of their
operands at any depth. Over the heap, `Mem.whole` follows the references, and `whole_same` says that
it reads the value that the word stands for: on the way down no object comes twice, so the number of
objects bounds the depth. What such an operation gives is made of new objects (`build_sound`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put)

variable {m : Mem} {σ : List Val} {ps rs : List Pair} {h : Heap} {H : List Nat} {w : Word}
  {v v' : Val} {a : Nat}

theorem cell_lt {c : Cell} (hc : h.cell? a = some c) : a < h.length := by
  unfold Heap.cell? at hc
  cases ha : h[a]? with
  | none => rw [ha] at hc; cases hc
  | some => exact (List.getElem?_eq_some_iff.1 ha).1

/-- A word stands for one value. -/
theorem Stands.unique (hn : H.Nodup) (s : Stands h H w v) : ∀ {v'}, Stands h H w v' → v = v' := by
  induction s with
  | num n => intro v' s'; cases s'; rfl
  | @node a c vs ha hc hlen _ ih =>
    intro v' s'
    cases s' with
    | @node _ c' vs' _ hc' hlen' hall' =>
      rw [hc] at hc'; cases hc'
      congr 1
      refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
      have := ih i h₁ (hall' i h₂)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
        using this
    | handle hk _ => exact absurd (List.mem_of_getElem? hk) ha
  | @handle a k hk _ =>
    intro v' s'
    cases s' with
    | node ha _ _ _ => exact absurd (List.mem_of_getElem? hk) ha
    | handle hk' _ =>
      rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hk).1 hn).1 (hk.trans hk'.symm)]

/-- The objects on the way down to a value of the size `n`, each of which holds the next: they are
distinct objects of the heap. -/
structure Above (h : Heap) (H : List Nat) (seen : List Nat) (n : Nat) : Prop where
  nodup : seen.Nodup
  larger : ∀ b ∈ seen, b < h.length ∧ ∃ u, Stands h H (.ref b) u ∧ n < sizeOf u

theorem Above.length {seen : List Nat} {n : Nat} (s : Above h H seen n) :
    seen.length ≤ h.length := by
  have := s.nodup.length_le_of_subset (l₂ := List.range h.length) fun b hb =>
    List.mem_range.2 (s.larger b hb).1
  rwa [List.length_range] at this

theorem Above.less {seen : List Nat} {n k : Nat} (s : Above h H seen n) (hk : k ≤ n) :
    Above h H seen k :=
  ⟨s.nodup, fun b hb => ⟨(s.larger b hb).1, (s.larger b hb).2.imp fun _ hu =>
    ⟨hu.1, Nat.lt_of_le_of_lt hk hu.2⟩⟩⟩

mutual

theorem whole_down (hn : m.handles.Nodup) : ∀ (v : Val) {w : Word} {n : Nat} {seen : List Nat},
    Stands m.heap m.handles w v → Above m.heap m.handles seen (sizeOf v) →
      m.heap.length < n + seen.length → Same (fun r r' => r = r') (m.whole n w) v.whole
  | .num k, w, n, seen, s, _, _ => by
    cases s
    cases n <;> exact rfl
  | .handle k, w, n, seen, s, hs, hl => by
    cases s with
    | handle hk hv =>
      obtain ⟨c, hc⟩ := hv
      have := hs.length
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Mem.whole, Mem.items, hc, List.mem_of_getElem? hk, ite_true, Val.whole]
      exact .stuck
  | .node vs, w, n, seen, s, hs, hl => by
    have s' := s
    cases s with
    | @node a c _ ha hc hlen hall =>
      have hnew : a ∉ seen := fun hm => by
        obtain ⟨_, u, hu, hlt⟩ := hs.larger a hm
        rw [hu.unique hn s'] at hlt
        exact Nat.lt_irrefl _ hlt
      have hs' : Above m.heap m.handles (a :: seen) (sizeOf vs) :=
        ⟨List.nodup_cons.2 ⟨hnew, hs.nodup⟩, fun b hb => by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ⟨cell_lt hc, _, s', by simp⟩
          · exact (hs.less (by simp)).larger b hb⟩
      have := hs'.length
      rw [List.length_cons] at this
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Mem.whole, Mem.items, hc, ha, ite_false, Val.whole]
      exact (wholes_down hn vs hlen hall hs' (by rw [List.length_cons]; omega)).bind fun a b hab =>
        by subst hab; exact rfl

theorem wholes_down (hn : m.handles.Nodup) : ∀ (vs : List Val) {ws : List Word} {n : Nat}
    {seen : List Nat}, ws.length = vs.length →
      (∀ i, i < vs.length → Stands m.heap m.handles (ws.getD i default) (vs.getD i default)) →
      Above m.heap m.handles seen (sizeOf vs) → m.heap.length < n + seen.length →
        Same (fun r r' => r = r') (each (m.whole n) ws) (wholes vs)
  | [], [], _, _, _, _, _, _ => rfl
  | v :: vs, w :: ws, n, seen, hlen, hall, hs, hl => by
    simp only [each, wholes]
    refine (whole_down hn v (hall 0 (Nat.zero_lt_succ _)) (hs.less (by simp; omega)) hl).bind
      fun a b hab => ?_
    refine (wholes_down hn vs (by simpa using hlen) (fun i hi => ?_) (hs.less (by simp)) hl).bind
      fun c d hcd => by subst hab hcd; exact rfl
    simpa only [List.getD_cons_succ] using hall (i + 1) (Nat.succ_lt_succ hi)
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen

end

/-- **A value is read whole alike in both runs.** -/
theorem whole_same (hn : m.handles.Nodup) (s : Stands m.heap m.handles w v) :
    Same (fun r r' => r = r') (counted.whole m w) (byValue.whole σ v) :=
  whole_down hn v s ⟨List.nodup_nil, nofun⟩ (Nat.lt_succ_self _)

theorem reads_same (s : Sound m σ (rs ++ ps)) : ∀ xs : List Var,
    Same (fun r r' => r = r') (reads counted m (words rs) xs) (reads byValue σ (vals rs) xs)
  | [] => rfl
  | x :: xs => by
    refine Same.bind (R := fun r r' => r = r') ?_ fun a b hab => ?_
    · rw [look_words, look_vals]
      exact whole_same s.nodup (s.stands_look (fun q hq => List.mem_append_left _ hq) x)
    · refine Same.bind (reads_same s xs) fun c d hcd => ?_
      subst hab hcd; exact rfl

/-! ## Trees made of new objects -/

theorem Sound.num {ps : List Pair} (n : Int64) (s : Sound m σ ps) :
    Sound m σ ((.num n, .num n) :: ps) :=
  s.of_count (fun q hq => (List.mem_cons.1 hq).elim (fun h => h ▸ .num n) (s.stands q)) fun b => by
    simp

mutual

/-- Over values, a tree is made as it is. -/
theorem build_value (σ : List Val) : ∀ t : Tree, build byValue σ t = (σ, t.val)
  | .num _ => rfl
  | .node ts => by simp only [build, builds_value σ ts, Tree.val]; rfl

theorem builds_value (σ : List Val) : ∀ ts : List Tree, builds byValue σ ts = (σ, treeVals ts)
  | [] => rfl
  | t :: ts => by simp only [builds, build_value σ t, builds_value σ ts, treeVals]

end

mutual

/-- **A tree is made alike in both runs.** -/
theorem build_sound : ∀ (t : Tree) {m : Mem} {ps : List Pair}, Sound m σ ps →
    Sound (build counted m t).1 σ (((build counted m t).2, t.val) :: ps)
  | .num n, _, _, s => s.num n
  | .node ts, m, ps, s => by
    obtain ⟨as, h₁, h₂, s'⟩ := builds_sound ts s
    have := s'.node
    rw [← h₁, ← h₂] at this
    exact this

theorem builds_sound : ∀ (ts : List Tree) {m : Mem} {ps : List Pair}, Sound m σ ps →
    ∃ as : List Pair, (builds counted m ts).2 = words as ∧ treeVals ts = vals as ∧
      Sound (builds counted m ts).1 σ (as ++ ps)
  | [], _, _, s => ⟨[], rfl, rfl, s⟩
  | t :: ts, m, ps, s => by
    obtain ⟨as, h₁, h₂, s'⟩ := builds_sound ts (build_sound t s)
    exact ⟨((build counted m t).2, t.val) :: as, by simp only [builds, h₁, words, List.map_cons],
      by simp only [treeVals, h₂, vals, List.map_cons], s'.perm List.perm_middle⟩

end

end Counts

end Stilt
