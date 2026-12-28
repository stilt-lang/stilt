import Stilt.Counts.Memory

/-!
# Making objects

A new node, a new handle and a `when`'s exchange keep the memory sound, and give what they give over
values.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

variable {m : Mem} {σ : List Val} {ps is : List Pair} {w x : Word} {v : Val}
  {vs : List Val} {a k : Nat}

/-- What a new object changes for the words that were there. -/
theorem Stands.push {h : Heap} {H H' : List Nat} (s : Stands h H w v) (c : Cell)
    (hH : ∀ (k : Nat) a, H[k]? = some a → H'[k]? = some a)
    (hnew : ∀ a ∈ H', a ∈ H ∨ a = h.length) :
    Stands (h ++ [some c]) H' w v := by
  have old : ∀ a d, h.cell? a = some d → (h ++ [some c]).cell? a = some d := fun a d hd => by
    rw [cell?_new, ite_eq_right (by have := Heap.cell?_lt hd; omega)]; exact hd
  exact s.mono hH (fun a ha => (hnew a ha).imp id fun he hl => by have := hl.lt; omega)
    (fun a d _ hd => ⟨d, old a d hd, rfl⟩) fun a _ ⟨d, hd⟩ => ⟨d, old a d hd⟩

/-- A new object, made of words that the program held, misses no candidate and is no constant. -/
theorem Sound.pushed (s : Sound m σ (is ++ ps)) :
    Suspected (m.heap ++ [some ⟨1, words is⟩]) (.ref m.heap.length :: words ps) m.cands ∧
      ∀ a, ¬ Constant (m.heap ++ [some ⟨1, words is⟩]) a := by
  have hnew : Heap.cell? (m.heap ++ [some ⟨1, words is⟩]) m.heap.length = some ⟨1, words is⟩ := by
    rw [cell?_new, ite_eq_left rfl]
  have hat : Reached (m.heap ++ [some ⟨1, words is⟩]) (.ref m.heap.length :: words ps)
      m.heap.length := .root (.inl List.mem_cons_self)
  have old : ∀ a d, m.heap.cell? a = some d →
      Heap.cell? (m.heap ++ [some ⟨1, words is⟩]) a = some d := fun a d hd => by
    rw [cell?_new, ite_eq_right (by have := Heap.cell?_lt hd; omega)]; exact hd
  refine ⟨s.suspected.step (fun _ => id) (fun y hy => .inr (.inl ?_))
    (fun y z ⟨d, hd, hz⟩ => .inl ⟨d, old y d hd, hz⟩) (fun y ⟨d, hd⟩ => ?_),
    fun a ⟨d, hd, h0⟩ => ?_⟩
  · rcases hy with hm | hc
    · rw [words, List.map_append] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hat.path (Edge.path ⟨_, hnew, hm⟩)
      · exact .root (.inl (List.mem_cons_of_mem _ hm))
    · exact absurd hc (s.counted y)
  · rw [cell?_new] at hd
    split at hd
    · rename_i he; exact .inr (he ▸ hat)
    · exact .inl ⟨d, hd⟩
  · rw [cell?_new] at hd
    split at hd
    · cases hd; simp at h0
    · exact s.counted a ⟨d, hd, h0⟩

/-- **A new node** stands for the values of the words it is made of. -/
theorem Sound.node (s : Sound m σ (is ++ ps)) :
    Sound (m.node (words is)).1 σ (((m.node (words is)).2, .node (vals is)) :: ps) := by
  have r := s.right
  rw [words, List.map_append] at r
  have carry : ∀ {w v}, Stands m.heap m.handles w v →
      Stands (m.heap ++ [some ⟨1, words is⟩]) m.handles w v := fun hs =>
    hs.push _ (fun _ _ => id) fun _ hm => .inl hm
  have hself : Stands (m.heap ++ [some ⟨1, words is⟩]) m.handles (.ref m.heap.length)
      (.node (vals is)) := by
    refine .node (fun hm => by have := s.made _ hm; omega)
      (by rw [cell?_new, ite_eq_left rfl]) (by simp) fun i hi => ?_
    have hi' : i < is.length := by simpa using hi
    have := carry (s.stands is[i] (List.mem_append_left _ (List.getElem_mem hi')))
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using this
  have back : ∀ a c, Heap.cell? (m.heap ++ [some ⟨1, words is⟩]) a = some c →
      a = m.heap.length ∧ c = ⟨1, words is⟩ ∨ m.heap.cell? a = some c := fun a c hc => by
    rw [cell?_new] at hc
    split at hc
    · rename_i he; cases hc; exact .inl ⟨he, rfl⟩
    · exact .inr hc
  exact {
    right := r.alloc
    suspected := s.pushed.1
    counted := s.pushed.2
    stands := fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hself
      · exact carry (s.stands p (List.mem_append_right _ hp))
    nodup := s.nodup
    made := fun a ha => by have := s.made a ha; simp only [Mem.node, List.length_append]; omega
    size := s.size
    shared := fun k a c hk hc => by
      rcases back a c hc with ⟨he, _⟩ | hc
      · have := s.made a (List.mem_of_getElem? hk); omega
      · obtain ⟨w, hw, hs⟩ := s.shared k a c hk hc
        exact ⟨w, hw, carry hs⟩
    nodes := fun a ⟨c, hc⟩ => by
      rcases back a c hc with ⟨rfl, _⟩ | hc
      · exact ⟨_, hself⟩
      · obtain ⟨v, hv⟩ := s.nodes a ⟨c, hc⟩
        exact ⟨v, carry hv⟩ }

/-- **A new handle** is a place of its own in the store, which holds the value it is given
(shared.std-sync). -/
theorem Sound.share (s : Sound m σ ((w, v) :: ps)) :
    Sound (m.share w).1 (σ ++ [v]) (((m.share w).2, .handle σ.length) :: ps) := by
  have s' : Sound m σ ([(w, v)] ++ ps) := s
  have r := s'.right
  rw [words, List.map_append] at r
  have hl : ∀ (k : Nat) a, m.handles[k]? = some a →
      (m.handles ++ [m.heap.length])[k]? = some a := fun k a hk => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk
  have carry : ∀ {w' v'}, Stands m.heap m.handles w' v' →
      Stands (m.heap ++ [some ⟨1, [w]⟩]) (m.handles ++ [m.heap.length]) w' v' := fun hs =>
    hs.push _ hl fun a ha => by simpa using ha
  have hnew : Heap.cell? (m.heap ++ [some ⟨1, [w]⟩]) m.heap.length = some ⟨1, [w]⟩ := by
    rw [cell?_new, ite_eq_left rfl]
  have hself : Stands (m.heap ++ [some ⟨1, [w]⟩]) (m.handles ++ [m.heap.length])
      (.ref m.heap.length) (.handle σ.length) :=
    .handle (by rw [← s.size]; simp) ⟨_, hnew⟩
  exact {
    right := r.alloc
    suspected := s'.pushed.1
    counted := s'.pushed.2
    stands := fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hself
      · exact carry (s.stands p (List.mem_cons_of_mem _ hp))
    nodup := List.nodup_append.2 ⟨s.nodup, by simp, fun a ha b hb => by
      have := s.made a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega⟩
    made := fun a ha => by
      simp only [Mem.share, List.length_append, List.length_cons, List.length_nil]
      rcases List.mem_append.1 ha with ha | ha
      · have := s.made a ha; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
    size := by simp [Mem.share, s.size]
    shared := fun k a c hk hc => by
      by_cases hlt : k < m.handles.length
      · have hk' : m.handles[k]? = some a := by
          rw [← List.getElem?_append_left (l₂ := [m.heap.length]) hlt]; exact hk
        have hc' : m.heap.cell? a = some c := by
          have := s.made a (List.mem_of_getElem? hk')
          simp only [Mem.share] at hc
          rwa [cell?_new, ite_eq_right (by omega)] at hc
        obtain ⟨w', hw, hs⟩ := s.shared k a c hk' hc'
        refine ⟨w', hw, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [← s.size]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact carry hs
      · have hk' : k = m.handles.length ∧ a = m.heap.length := by
          have h₁ := (List.getElem?_eq_some_iff.1 hk).1
          simp only [Mem.share, List.length_append, List.length_cons, List.length_nil] at h₁
          have : k = m.handles.length := by omega
          subst this
          simp only [Mem.share, List.getElem?_concat_length, Option.some.injEq] at hk
          exact ⟨rfl, hk.symm⟩
        obtain ⟨rfl, rfl⟩ := hk'
        simp only [Mem.share] at hc
        rw [hnew] at hc; cases hc
        refine ⟨w, rfl, ?_⟩
        rw [s.size, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
        exact carry (s.stands _ List.mem_cons_self)
    nodes := fun a ⟨c, hc⟩ => by
      simp only [Mem.share] at hc
      rw [cell?_new] at hc
      split at hc
      · rename_i he; subst he; exact ⟨_, hself⟩
      · obtain ⟨v, hv⟩ := s.nodes a ⟨c, hc⟩
        exact ⟨v, carry hv⟩ }

/-- **A `when` takes the value out of a handle's object and puts one in its place**, whatever holds
the handle: every copy of it reaches the value that is there now (values.shared). -/
theorem Sound.swap (s : Sound m σ ((w, v) :: ps)) (hx : (x, .handle k) ∈ ps) :
    ∃ m' w', m.swap x w = .ok (m', w') ∧ m'.handles = m.handles ∧
      Sound m' (σ.set k v) ((w', σ.getD k default) :: ps) := by
  have hxs := s.stands _ (List.mem_cons_of_mem _ hx)
  obtain ⟨a, rfl, hk, c, hc⟩ : ∃ a, x = .ref a ∧ m.handles[k]? = some a ∧ Live m.heap a := by
    cases hxs with
    | handle hk hl => exact ⟨_, rfl, hk, hl⟩
  have ha := List.mem_of_getElem? hk
  obtain ⟨w₀, hi, hs₀⟩ := s.shared k a c hk hc
  refine ⟨⟨m.heap.write a (some { c with items := [w] }), m.handles, m.cands⟩, w₀,
    by simp [Mem.swap, hc, ha, hi], rfl, ?_⟩
  have hself := Heap.cell?_write_same hc (some { c with items := [w] })
  have hne : ∀ b, b ≠ a → (m.heap.write a (some { c with items := [w] })).cell? b =
      m.heap.cell? b := fun b hb => Heap.cell?_write_ne hb _
  have live : ∀ b, Live m.heap b → Live (m.heap.write a (some { c with items := [w] })) b :=
    fun b ⟨d, hd⟩ => by
      by_cases hb : b = a
      · subst hb; exact ⟨_, hself⟩
      · exact ⟨d, (hne b hb).trans hd⟩
  have back : ∀ b, Live (m.heap.write a (some { c with items := [w] })) b → Live m.heap b :=
    fun b ⟨d, hd⟩ => by
      by_cases hb : b = a
      · subst hb; exact ⟨c, hc⟩
      · exact ⟨d, (hne b hb).symm.trans hd⟩
  have carry : ∀ {w' v'}, Stands m.heap m.handles w' v' →
      Stands (m.heap.write a (some { c with items := [w] })) m.handles w' v' := fun hs =>
    hs.mono (fun _ _ => id) (fun _ hm => .inl hm)
      (fun b d hb hd => ⟨d, (hne b fun he => hb (he ▸ ha)).trans hd, rfl⟩) fun b _ hl => live b hl
  have hroot : Reached (m.heap.write a (some { c with items := [w] })) (w₀ :: words ps) a :=
    .root (.inl (List.mem_cons_of_mem _ (mem_words hx)))
  exact {
    right := by
      refine s.right.write hc (fun b hb => ?_) (fun d hd => ?_) (by simp)
      · simp only [Builds.countIn, hi, List.map_cons, List.count_cons, List.count_nil]; omega
      · cases hd
        have h₁ := s.right.counts a c hc
        have h₂ := Heap.refs_write hc (some { c with items := [w] }) a
        simp only [Builds.countIn, hi, List.map_cons, List.count_cons, List.count_nil] at h₁ h₂ ⊢
        omega
    suspected := s.suspected.step (fun _ => id)
      (fun y hy => .inr (.inl (by
        rcases hy with hm | hc
        · rcases List.mem_cons.1 hm with he | hm
          · exact hroot.path (Edge.path ⟨_, hself, by simp only; rw [he]; exact List.mem_cons_self⟩)
          · exact .root (.inl (List.mem_cons_of_mem _ hm))
        · exact absurd hc (s.counted y))))
      (fun y z ⟨d, hd, hz⟩ => by
        by_cases hy : y = a
        · subst hy
          rw [hc] at hd; cases hd
          rw [hi] at hz
          refine .inr (.root (.inl ?_))
          rw [List.mem_singleton.1 hz]; exact List.mem_cons_self
        · exact .inl ⟨d, (hne y hy).trans hd, hz⟩)
      fun y hl => .inl (back y hl)
    counted := fun b ⟨d, hd, h0⟩ => by
      by_cases hb : b = a
      · subst hb
        have := hself.symm.trans hd; cases this
        exact s.counted b ⟨c, hc, h0⟩
      · exact s.counted b ⟨d, (hne b hb).symm.trans hd, h0⟩
    stands := fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact carry hs₀
      · exact carry (s.stands p (List.mem_cons_of_mem _ hp))
    nodup := s.nodup
    made := fun b hb => by simpa using s.made b hb
    size := by simp [s.size]
    shared := fun j b d hj hd => by
      by_cases hb : b = a
      · subst hb
        have := hself.symm.trans hd; cases this
        have hjk : j = k := by
          have h₁ := (List.getElem?_eq_some_iff.1 hj)
          have h₂ := (List.getElem?_eq_some_iff.1 hk)
          exact s.nodup.getElem_inj.1 (h₁.2.trans h₂.2.symm)
        subst hjk
        have hlt : j < σ.length := by
          rw [← s.size]; exact (List.getElem?_eq_some_iff.1 hj).1
        refine ⟨w, rfl, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
        exact carry (s.stands _ List.mem_cons_self)
      · obtain ⟨w', hw, hs⟩ := s.shared j b d hj ((hne b hb).symm.trans hd)
        have hjk : k ≠ j := fun he => hb (by
          subst he; rw [hk] at hj; exact (Option.some.inj hj).symm)
        refine ⟨w', hw, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hjk, ← List.getD_eq_getElem?_getD]
        exact carry hs
    nodes := fun b hl => by
      obtain ⟨v', hv⟩ := s.nodes b (back b hl)
      exact ⟨v', carry hv⟩ }

end Counts

end Stilt
