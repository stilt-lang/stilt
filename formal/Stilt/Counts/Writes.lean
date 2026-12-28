import Stilt.Counts.Objects

/-!
# Writing to objects

The test of a write (`Sound.own`) copies an object that something else holds, and the write in place
(`Sound.edit`) needs a count of 1, which the test gives. So a write in place never faults: nothing
else that the program holds reaches the object it changes (`Right.alone`). `Sound.rebuild` is a new
value made in the memory of one that the program has finished with.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

variable {m : Mem} {σ : List Val} {ps is new out : List Pair} {x : Word} {v : Val} {vs : List Val}
  {a : Nat}

/-- What an object that a word stands for a node with holds, paired with its values. -/
theorem Stands.items {h : Heap} {H : List Nat} (s : Stands h H x (.node vs)) :
    ∃ a c, x = .ref a ∧ a ∉ H ∧ h.cell? a = some c ∧ c.items.length = vs.length ∧
      words (c.items.zip vs) = c.items ∧ vals (c.items.zip vs) = vs ∧
      ∀ p ∈ c.items.zip vs, Stands h H p.1 p.2 := by
  cases s with
  | @node a c _ ha hc hlen hall =>
    refine ⟨a, c, rfl, ha, hc, hlen, List.map_fst_zip (by omega), List.map_snd_zip (by omega),
      fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_zip] at hi
    have := hall i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at this
    simpa using this

/-- **The test of a write gives an object that nothing else holds**, which stands for the same
value, whatever held the first one. -/
theorem Sound.own (s : Sound m σ ((x, .node vs) :: ps)) :
    ∃ m' a, m.own x = .ok (m', .ref a) ∧ m'.handles = m.handles ∧
      Sound m' σ ((.ref a, .node vs) :: ps) ∧ ∃ c, m'.heap.cell? a = some c ∧ c.rc = 1 := by
  obtain ⟨a, c, rfl, ha, hc, _, hw, hv, hs⟩ := (s.stands _ List.mem_cons_self).items
  by_cases h1 : c.rc = 1
  · exact ⟨m, a, by simp [Mem.own, hc, ha, h1], rfl, s, c, hc, h1⟩
  obtain ⟨m₁, h₁, s₁, _⟩ := s.dupAll _ hs
  have hh₁ : m₁.handles = m.handles := by
    have : ∀ (ws : List Word) (m m₁ : Mem), Mem.dupAll ws m = .ok m₁ → m₁.handles = m.handles := by
      intro ws
      induction ws with
      | nil => intro m m₁ h; simp only [Mem.dupAll, Except.ok.injEq] at h; rw [h]
      | cons w ws ih =>
        intro m m₁ h
        simp only [Mem.dupAll] at h
        split at h
        · rename_i m₂ h₂
          refine (ih _ _ h).trans ?_
          unfold Mem.dup at h₂
          split at h₂
          · cases h₂; rfl
          · split at h₂ <;> cases h₂; rfl
        · cases h
    exact this _ _ _ h₁
  have s₂ := s₁.node
  rw [hv] at s₂
  have s₂' := s₂.perm (qs := [(.ref a, .node vs)] ++ ((m₁.node (words (c.items.zip vs))).2,
    .node vs) :: ps) (List.Perm.swap _ _ _)
  obtain ⟨m₃, h₃, s₃, hh₃, sh⟩ := s₂'.drop
  rw [hw] at h₁ h₃ s₃ sh
  refine ⟨m₃, m₁.heap.length, ?_, hh₃.trans hh₁, s₃, ?_⟩
  · have h₃' : (m₁.node c.items).1.drop [.ref a] = .ok m₃ := h₃
    simp only [Mem.own, hc, ha, h1, ite_false, h₁, h₃']
    rfl
  · -- The copy is new, so the one reference to it is the one in hand.
    obtain ⟨d, hd⟩ := s₃.right.held m₁.heap.length List.mem_cons_self
    refine ⟨d, hd, ?_⟩
    have hcount := s₃.right.counts _ d hd
    have h0 : d.rc ≠ 0 := fun hz => s₃.counted _ ⟨d, hd, hz⟩
    have fresh : ∀ w ∈ c.items ++ words ps, w ≠ .ref m₁.heap.length := fun w hm he => by
      have hm' : w ∈ words (c.items.zip vs ++ (.ref a, .node vs) :: ps) := by
        rw [words, List.map_append, List.map_cons]
        rcases List.mem_append.1 hm with hm | hm
        · refine List.mem_append_left _ ?_
          rw [show List.map (·.1) (c.items.zip vs) = c.items from hw]; exact hm
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
      have := (s₁.right.held _ (he ▸ hm')).lt
      omega
    have hps : (words ps).count (.ref m₁.heap.length) = 0 :=
      List.count_eq_zero.2 fun hm => fresh _ (List.mem_append_right _ hm) rfl
    have hrefs : m₃.heap.refs m₁.heap.length = 0 := Nat.eq_zero_of_not_pos fun hp => by
      obtain ⟨y, e⟩ := refs_pos.1 hp
      obtain ⟨d', hd', hm⟩ := sh.edge e
      simp only [Mem.node] at hd'
      rw [cell?_new] at hd'
      split at hd'
      · cases hd'
        exact fresh _ (List.mem_append_left _ hm) rfl
      · have := (s₁.right.items y _ ⟨d', hd', hm⟩).lt; omega
    have hnode : (m₁.node c.items).2 = .ref m₁.heap.length := rfl
    simp only [words, List.map_cons, hnode, List.count_cons_self] at hcount hps
    omega

/-- **A write in place** changes what one word stands for, when its object has one reference alone:
`f` gives what the object holds from now on, `new`, and what it holds no more, `out`, of what it
held and the words `is` that the program gives it. What it holds no more is released. -/
theorem Sound.edit {c : Cell} {f : List Word → List Word × List Word}
    (s : Sound m σ ((.ref a, .node vs) :: (is ++ ps))) (hc : m.heap.cell? a = some c)
    (h1 : c.rc = 1) (hf : f c.items = (words new, words out))
    (hcount : ∀ b, (words new).count (.ref b) + (words out).count (.ref b) =
      c.items.count (.ref b) + (words is).count (.ref b))
    (hst : ∀ p ∈ new ++ out, Stands m.heap m.handles p.1 p.2) :
    ∃ m', m.edit (.ref a) f = .ok m' ∧ m'.handles = m.handles ∧
      Sound m' σ ((.ref a, .node (vals new)) :: ps) := by
  have ha : a ∉ m.handles := by
    cases s.stands _ List.mem_cons_self with
    | node ha => exact ha
  have r := s.right
  simp only [words, List.map_cons, List.map_append] at r
  obtain ⟨hr0, hroot⟩ := r.sole hc h1
  have hi0 : c.items.count (.ref a) = 0 := by have := Heap.count_le_refs hc a; omega
  have his : (words is).count (.ref a) = 0 :=
    List.count_eq_zero.2 fun hm => hroot (List.mem_append_left _ hm)
  have hself := Heap.cell?_write_same hc (some ⟨1, words new⟩)
  have hne : ∀ b, b ≠ a → (m.heap.write a (some ⟨1, words new⟩)).cell? b = m.heap.cell? b :=
    fun b hb => Heap.cell?_write_ne hb _
  have live : ∀ b, Live m.heap b ↔ Live (m.heap.write a (some ⟨1, words new⟩)) b := fun b => by
    by_cases hb : b = a
    · subst hb; exact ⟨fun _ => ⟨_, hself⟩, fun _ => ⟨c, hc⟩⟩
    · unfold Live; rw [hne b hb]
  have carry : ∀ {w v}, w ≠ .ref a → Stands m.heap m.handles w v →
      Stands (m.heap.write a (some ⟨1, words new⟩)) m.handles w v := fun hw hs =>
    hs.elsewhere hr0 hw hne
  have hnot : ∀ p ∈ new ++ out, p.1 ≠ .ref a := fun p hp he => by
    have := hcount a
    rcases List.mem_append.1 hp with hp | hp <;>
    · have := List.count_pos_iff.2 (he ▸ mem_words hp)
      omega
  have hself' : Stands (m.heap.write a (some ⟨1, words new⟩)) m.handles (.ref a)
      (.node (vals new)) := by
    refine .node ha hself (by simp) fun i hi => ?_
    have hi' : i < new.length := by simpa using hi
    have hm := List.mem_append_left out (List.getElem_mem hi')
    have := carry (hnot _ hm) (hst _ hm)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using this
  have hroot' : Reached (m.heap.write a (some ⟨1, words new⟩))
      (words (out ++ (.ref a, .node (vals new)) :: ps)) a := .root (.inl (by simp))
  have s' : Sound { m with heap := m.heap.write a (some ⟨1, words new⟩) } σ
      (out ++ (.ref a, .node (vals new)) :: ps) := {
    right := by
      refine s.right.write hc (fun b hb => ?_) (fun d hd => ?_) (by simp)
      · have hab : Word.ref a ≠ .ref b := fun he => hb (by injection he with he; exact he.symm)
        have := hcount b
        simp only [Builds.countIn, words, List.map_cons, List.map_append, List.count_append,
          List.count_cons_of_ne hab] at this ⊢
        omega
      · cases hd
        have h₂ := Heap.refs_write hc (some ⟨1, words new⟩) a
        have := hcount a
        have hps : (words ps).count (.ref a) = 0 :=
          List.count_eq_zero.2 fun hm => hroot (List.mem_append_right _ hm)
        simp only [Builds.countIn, words, List.map_cons, List.map_append, List.count_append,
          List.count_cons_self] at this h₂ hps his ⊢
        omega
    suspected := s.suspected.step (fun _ => id)
      (fun y hy => .inr (.inl (by
        rcases hy with hm | hk
        · simp only [words, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hm
          rcases hm with he | hm | hm
          · injection he with he; exact he ▸ hroot'
          · have : 0 < (words is).count (.ref y) := List.count_pos_iff.2 hm
            have hcy := hcount y
            by_cases hy : 0 < (words new).count (.ref y)
            · exact hroot'.path (Edge.path ⟨_, hself, List.count_pos_iff.1 hy⟩)
            · refine .root (.inl ?_)
              have : .ref y ∈ words out := List.count_pos_iff.1 (by omega)
              simp only [words, List.map_append, List.mem_append]
              exact .inl this
          · refine .root (.inl ?_)
            simp only [words, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
            exact .inr (.inr hm)
        · exact absurd hk (s.counted y))))
      (fun y z ⟨d, hd, hz⟩ => by
        by_cases hy : y = a
        · subst hy
          rw [hc] at hd; cases hd
          have := List.count_pos_iff.2 hz
          have hcz := hcount z
          by_cases hn : 0 < (words new).count (.ref z)
          · exact .inl ⟨_, hself, List.count_pos_iff.1 hn⟩
          · refine .inr (.root (.inl ?_))
            have : .ref z ∈ words out := List.count_pos_iff.1 (by omega)
            simp only [words, List.map_append, List.mem_append]
            exact .inl this
        · exact .inl ⟨d, (hne y hy).trans hd, hz⟩)
      fun y hl => .inl ((live y).2 hl)
    counted := fun b ⟨d, hd, h0⟩ => by
      by_cases hb : b = a
      · subst hb
        have := hself.symm.trans hd; cases this
        simp at h0
      · exact s.counted b ⟨d, (hne b hb).symm.trans hd, h0⟩
    stands := fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · exact carry (hnot p (List.mem_append_right _ hp)) (hst p (List.mem_append_right _ hp))
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hself'
        · exact carry (fun he => hroot (List.mem_append_right _ (he ▸ mem_words hp)))
            (s.stands p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    nodup := s.nodup
    made := fun b hb => by simpa using s.made b hb
    size := s.size
    shared := fun j b d hj hd => by
      have hb : b ≠ a := fun he => ha (he ▸ List.mem_of_getElem? hj)
      have hd' := (hne b hb).symm.trans hd
      obtain ⟨w', hw, hs⟩ := s.shared j b d hj hd'
      refine ⟨w', hw, carry (fun he => ?_) hs⟩
      have := refs_pos.2 ⟨b, d, hd', by rw [hw, he]; exact List.mem_cons_self⟩
      omega
    nodes := fun b hl => by
      by_cases hb : b = a
      · subst hb; exact ⟨_, hself'⟩
      · obtain ⟨v', hv⟩ := s.nodes b ((live b).2 hl)
        exact ⟨v', carry (fun he => hb (by injection he)) hv⟩ }
  obtain ⟨m', h', s'', hh, _⟩ := s'.drop
  exact ⟨m', by simp only [Mem.edit, hc, h1, ite_true, hf]; exact h', hh, s''⟩

/-- **Building in a value's memory gives what building anew gives** (values.consumed-parameters):
the same value, and every other word stands for what it did. -/
theorem Sound.rebuild (s : Sound m σ ((x, v) :: (is ++ ps))) :
    ∃ m' w', m.rebuild x (words is) = .ok (m', w') ∧ m'.handles = m.handles ∧
      Sound m' σ ((w', .node (vals is)) :: ps) := by
  have other : ∃ m', (m.node (words is)).1.drop [x] = .ok m' ∧ m'.handles = m.handles ∧
      Sound m' σ (((m.node (words is)).2, .node (vals is)) :: ps) := by
    have s₁ := (s.perm (qs := is ++ (x, v) :: ps) List.perm_middle.symm).node
    obtain ⟨m', h', s', hh, _⟩ := (s₁.perm (qs := [(x, v)] ++ ((m.node (words is)).2,
      .node (vals is)) :: ps) (List.Perm.swap _ _ _)).drop
    exact ⟨m', h', hh, s'⟩
  obtain ⟨m', h', hh, s'⟩ := other
  cases x with
  | num n => exact ⟨m', _, by simp only [Mem.rebuild, h'], hh, s'⟩
  | ref a =>
    have hx := s.stands _ List.mem_cons_self
    obtain ⟨c, hc⟩ := hx.live
    by_cases h1 : c.rc = 1 ∧ a ∉ m.handles
    · cases hx with
      | handle hk => exact absurd (List.mem_of_getElem? hk) h1.2
      | node ha hc' hlen hall =>
        obtain ⟨b, d, he, _, hd, _, hw, _, hs⟩ := (Stands.node ha hc' hlen hall).items
        injection he with he; subst he
        rw [hc] at hd; cases hd
        obtain ⟨m₁, h₁, hh₁, s₁⟩ := s.edit (new := is) (out := c.items.zip _)
          (f := fun old => (words is, old)) hc h1.1 (by rw [hw])
          (fun b => by rw [hw]; omega) fun p hp => by
            rcases List.mem_append.1 hp with hp | hp
            · exact s.stands p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
            · exact hs p hp
        exact ⟨m₁, _, by simp only [Mem.rebuild, hc, h1, not_false_eq_true, and_self, ite_true, h₁],
          hh₁, s₁⟩
    · exact ⟨m', _, by simp only [Mem.rebuild, hc, h1, ite_false, h'], hh, s'⟩

end Counts

end Stilt
