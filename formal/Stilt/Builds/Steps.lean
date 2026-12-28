import Stilt.Builds.Counts

/-!
# Steps of the heap

What counting, making, changing and releasing a list do to a heap whose counts are right: the
counts stay right, and every other word that code holds stands for what it did and reaches alone
what it did.
-/

namespace Stilt

namespace Builds

/-! ## The lists on the way to a part -/

/-- The list at `b` is `w`'s, or one on the way from it by the indexes `is`. -/
def On (h : Heap) (b : Nat) : Word → List Int64 → Prop
  | .num _, _ => False
  | .ref a, [] => a = b
  | .ref a, i :: is => a = b ∨ ∃ c k, h.cell? a = some c ∧ slot? i c.items.length = some k ∧
      On h b (c.items.getD k default) is

/-- A path along which every list is held alone stays so when a list that isn't on it changes. -/
theorem Sole.off {h h' : Heap} {w : Word} {is : List Int64} {b : Nat} (hs : Sole h w is)
    (hn : ¬ On h b w is) (hh : ∀ a, a ≠ b → h'.cell? a = h.cell? a) : Sole h' w is := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n => exact hs
    | ref a => obtain ⟨c, hc, h1⟩ := hs; exact ⟨c, (hh a hn).trans hc, h1⟩
  | cons i is ih =>
    cases w with
    | num n => exact hs
    | ref a =>
      obtain ⟨c, k, hc, h1, hk, hs⟩ := hs
      exact ⟨c, k, (hh a fun he => hn (.inl he)).trans hc, h1, hk,
        ih hs fun ho => hn (.inr ⟨c, k, hc, hk, ho⟩)⟩

/-- A list on a path held alone has the count 1, and is where the path starts or an element of
another list on the path. -/
theorem Sole.on {h : Heap} {w : Word} {is : List Int64} {b : Nat} (hs : Sole h w is)
    (ho : On h b w is) : (∃ c, h.cell? b = some c ∧ c.rc = 1) ∧
      (w = .ref b ∨ ∃ a c, h.cell? a = some c ∧ .ref b ∈ c.items ∧ On h a w is) := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n => exact ho.elim
    | ref a => cases ho; exact ⟨hs, .inl rfl⟩
  | cons i is ih =>
    cases w with
    | num n => exact ho.elim
    | ref a =>
      obtain ⟨c, k, hc, h1, hk, hs⟩ := hs
      rcases ho with rfl | ⟨c', k', hc', hk', ho⟩
      · exact ⟨⟨c, hc, h1⟩, .inl rfl⟩
      · obtain rfl : c' = c := by rw [hc] at hc'; exact (Option.some.inj hc').symm
        obtain rfl : k' = k := by rw [hk] at hk'; exact (Option.some.inj hk').symm
        obtain ⟨h1', hw⟩ := ih hs ho
        refine ⟨h1', .inr ?_⟩
        rcases hw with hw | ⟨a', c'', hc'', hm, ho'⟩
        · exact ⟨a, c', hc, hw ▸ getD_mem (slot?_lt hk), .inl rfl⟩
        · exact ⟨a', c'', hc'', hm, .inr ⟨c', k', hc, hk, ho'⟩⟩

/-- No word of `ps` reaches the list at `b` on a path held alone. -/
def Clear (h : Heap) (ps : List Pair) (b : Nat) : Prop :=
  ∀ p ∈ ps, ∀ is, Sole h p.1 is → ¬ On h b p.1 is

theorem Clear.sub {h : Heap} {ps qs : List Pair} {b : Nat} (hc : Clear h ps b)
    (hs : ∀ p ∈ qs, p ∈ ps) : Clear h qs b := fun p hm => hc p (hs p hm)

/-- Two lists that both refer to `b` count two references to it. -/
theorem Heap.two_refs {h : Heap} {a a' b : Nat} {c c' : Cell} (hne : a ≠ a')
    (hc : h.cell? a = some c) (hc' : h.cell? a' = some c') (hm : .ref b ∈ c.items)
    (hm' : .ref b ∈ c'.items) : 2 ≤ h.refs b := by
  have h₁ := Heap.refs_write hc none b
  have h₂ := Heap.count_le_refs (h := h.write a none) (a := a') (c := c')
    ((Heap.cell?_write_ne (Ne.symm hne) _).trans hc') b
  have := List.count_pos_iff.2 hm
  have := List.count_pos_iff.2 hm'
  simp only [countIn] at h₁
  omega

/-- A list that code holds another reference to is on no path held alone. -/
theorem Good.clear_root {h : Heap} {ps : List Pair} {a : Nat} {v : Val}
    (g : Good h ((.ref a, v) :: ps)) : Clear h ps a := by
  intro p hm is hs ho
  obtain ⟨⟨c, hc, h1⟩, hw⟩ := hs.on ho
  obtain ⟨hr, hp⟩ := g.sole hc h1
  rcases hw with hw | ⟨a', c', hc', hm', _⟩
  · exact hp p hm hw
  · exact Heap.not_mem_of_refs hr hc' hm'

/-- A list that one off those paths refers to is off them too. -/
theorem Good.clear_item {h : Heap} {ps qs : List Pair} {a b : Nat} {c : Cell} (g : Good h qs)
    (hq : ∀ p ∈ ps, p ∈ qs) (ha : Clear h ps a) (hc : h.cell? a = some c) (hm : .ref b ∈ c.items) :
    Clear h ps b := by
  intro p hp is hs ho
  obtain ⟨⟨c', hc', h1⟩, hw⟩ := hs.on ho
  have hcount := g.counts b c' hc'
  have h₁ := Heap.count_le_refs hc b
  have h₂ := List.count_pos_iff.2 hm
  rcases hw with hw | ⟨a', c'', hc'', hm', ho'⟩
  · have : 0 < roots qs b := List.count_pos_iff.2 (List.mem_map.2 ⟨p, hq p hp, hw⟩)
    omega
  · by_cases he : a = a'
    · exact ha p hp is hs (he ▸ ho')
    · have := Heap.two_refs he hc hc'' hm hm'
      omega

/-! ## One reference more -/

theorem dup_ref (h : Heap) (a : Nat) :
    dup h (.ref a) = h ∨ ∃ c, h.cell? a = some c ∧ c.rc ≠ 0 ∧
      dup h (.ref a) = h.write a (some { c with rc := c.rc + 1 }) := by
  cases hc : h.cell? a with
  | none => exact .inl (by simp only [dup, hc])
  | some c =>
    by_cases h0 : c.rc = 0
    · exact .inl (by simp only [dup, hc, h0, ite_true])
    · exact .inr ⟨c, rfl, h0, by simp only [dup, hc, h0, ite_false]⟩

theorem dup_cell? {h : Heap} {w : Word} {a : Nat} {c : Cell} (hc : h.cell? a = some c) :
    ∃ c', (dup h w).cell? a = some c' ∧ c'.items = c.items := by
  cases w with
  | num n => exact ⟨c, hc, rfl⟩
  | ref b =>
    rcases dup_ref h b with hd | ⟨d, hd, _, he⟩
    · exact ⟨c, by rw [hd]; exact hc, rfl⟩
    · rw [he]
      by_cases hab : a = b
      · subst hab
        rw [hc] at hd; cases hd
        exact ⟨_, Heap.cell?_write_same hc _, rfl⟩
      · exact ⟨c, (Heap.cell?_write_ne hab _).trans hc, rfl⟩

@[simp] theorem Heap.length_write (h : Heap) (a : Nat) (o : Option Cell) :
    (h.write a o).length = h.length := List.length_set

@[simp] theorem dup_length (h : Heap) (w : Word) : (dup h w).length = h.length := by
  cases w with
  | num n => rfl
  | ref a =>
    rcases dup_ref h a with hd | ⟨_, _, _, hd⟩
    · rw [hd]
    · rw [hd, Heap.length_write]

/-- A copy of a word: one reference more, to a word that code holds. -/
theorem Good.dup {h : Heap} {ps qs : List Pair} {w : Word} {v : Val} (g : Good h qs)
    (hr : Reads h w v) (hc : ∀ a, w = .ref a → Clear h ps a) :
    Good (dup h w) ((w, v) :: qs) ∧ Keeps h (dup h w) ps := by
  cases w with
  | num n => cases hr.ofNum; exact ⟨g.addNum n, .refl h ps⟩
  | ref a =>
    obtain ⟨c, vs, hcell, rfl, _, _⟩ := hr.items
    have hmono : ∀ {w v}, Reads h w v → Reads (Builds.dup h (.ref a)) w v := fun hr =>
      hr.mono fun _ _ => dup_cell?
    have hreads : ∀ p ∈ ((Word.ref a, Val.list vs) :: qs), Reads (Builds.dup h (.ref a)) p.1 p.2 :=
      fun p hm => by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hmono hr
        · exact hmono (g.reads p hm)
    by_cases h0 : c.rc = 0
    · have hd : Builds.dup h (.ref a) = h := by simp [Builds.dup, hcell, h0]
      rw [hd] at hreads ⊢
      refine ⟨⟨hreads, fun b d hb => ?_, g.made⟩, .refl h ps⟩
      by_cases he : a = b
      · subst he; rw [hcell] at hb; cases hb; exact .inl h0
      · simpa [roots_cons, he] using g.counts b d hb
    · have hd : Builds.dup h (.ref a) = h.write a (some { c with rc := c.rc + 1 }) := by
        simp [Builds.dup, hcell, h0]
      rw [hd] at hreads hmono ⊢
      have hrefs : ∀ b,
          (h.write a (some { c with rc := c.rc + 1 })).refs b = h.refs b := fun b => by
        have := Heap.refs_write hcell (some { c with rc := c.rc + 1 }) b
        simp only [countIn] at this
        omega
      refine ⟨⟨hreads, fun b d hb => ?_, fun b d hb => ?_⟩, fun p hm =>
        ⟨fun v hv => hmono hv, fun is hs => hs.off (hc a rfl p hm is hs) fun b hb =>
          Heap.cell?_write_ne hb _⟩⟩
      · rw [hrefs]
        by_cases he : b = a
        · subst he
          rw [Heap.cell?_write_same hcell] at hb; cases hb
          have := g.counts b c hcell
          simp only [roots_cons, ite_true]
          omega
        · rw [Heap.cell?_write_ne he] at hb
          simpa [roots_cons, Ne.symm he] using g.counts b d hb
      · rw [Heap.length_write]
        by_cases he : b = a
        · subst he
          rw [Heap.cell?_write_same hcell] at hb; cases hb
          exact g.made b c hcell
        · rw [Heap.cell?_write_ne he] at hb
          exact g.made b d hb

/-! ## A new list -/

theorem Heap.cell?_append_lt {h : Heap} {a : Nat} (o : Option Cell) (ha : a < h.length) :
    Heap.cell? (h ++ [o]) a = h.cell? a := by simp [Heap.cell?, List.getElem?_append_left ha]

theorem Heap.cell?_append_new (h : Heap) (o : Option Cell) :
    Heap.cell? (h ++ [o]) h.length = o := by simp [Heap.cell?]

theorem Heap.cell?_append {h : Heap} {a : Nat} {o : Option Cell} {c : Cell}
    (hc : Heap.cell? (h ++ [o]) a = some c) :
    h.cell? a = some c ∨ a = h.length ∧ o = some c := by
  by_cases ha : a < h.length
  · rw [Heap.cell?_append_lt o ha] at hc; exact .inl hc
  · by_cases he : a = h.length
    · subst he; rw [Heap.cell?_append_new] at hc; exact .inr ⟨rfl, hc⟩
    · have : Heap.cell? (h ++ [o]) a = none := by
        simp [Heap.cell?, List.getElem?_eq_none (show (h ++ [o]).length ≤ a by simp; omega)]
      rw [this] at hc; cases hc

theorem Heap.refs_append (h : Heap) (o : Option Cell) (b : Nat) :
    Heap.refs (h ++ [o]) b = h.refs b + countIn (.ref b) o := by simp [Heap.refs]

theorem Good.lt {h : Heap} {ps : List Pair} (g : Good h ps) {p : Pair} (hm : p ∈ ps) {a : Nat}
    (ha : p.1 = .ref a) : a < h.length := by
  have := g.reads p hm
  rw [ha] at this
  obtain ⟨c, _, hc, _⟩ := this.items
  exact Heap.cell?_lt hc

/-- A new list takes the references that code holds to its elements, and code holds the one to
it. -/
theorem Good.alloc {h : Heap} {is ps : List Pair} (g : Good h (is ++ ps)) :
    Good (alloc h (is.map (·.1))).1 (((alloc h (is.map (·.1))).2, .list (is.map (·.2))) :: ps) ∧
      Keeps h (alloc h (is.map (·.1))).1 ps ∧
      Sole (alloc h (is.map (·.1))).1 (alloc h (is.map (·.1))).2 [] := by
  simp only [Builds.alloc]
  have hold : ∀ a c, h.cell? a = some c →
      Heap.cell? (h ++ [some ⟨1, is.map (·.1)⟩]) a = some c := fun a c hc =>
    (Heap.cell?_append_lt _ (Heap.cell?_lt hc)).trans hc
  have hmono : ∀ {w v}, Reads h w v → Reads (h ++ [some ⟨1, is.map (·.1)⟩]) w v := fun hr =>
    hr.mono fun a c hc => ⟨c, hold a c hc, rfl⟩
  have hsole : ∀ {w is'}, Sole h w is' → Sole (h ++ [some ⟨1, is.map (·.1)⟩]) w is' := by
    intro w is'
    induction is' generalizing w with
    | nil =>
      cases w with
      | num n => exact id
      | ref a => exact fun ⟨c, hc, h1⟩ => ⟨c, hold a c hc, h1⟩
    | cons i is' ih =>
      cases w with
      | num n => exact id
      | ref a => exact fun ⟨c, k, hc, h1, hk, hs⟩ => ⟨c, k, hold a c hc, h1, hk, ih hs⟩
  refine ⟨⟨fun p hm => ?_, fun a c hc => ?_, fun a c hc b hb => ?_⟩, fun p hm =>
    ⟨fun v hv => hmono hv, fun is' hs => hsole hs⟩, ⟨_, Heap.cell?_append_new h _, rfl⟩⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · refine .list (Heap.cell?_append_new h _) (by simp) fun i hi => ?_
      have hi' : i < is.length := by simpa using hi
      have := g.reads is[i] (List.mem_append_left _ (List.getElem_mem hi'))
      simpa [List.getD_eq_getElem?_getD, hi'] using hmono this
    · exact hmono (g.reads p (List.mem_append_right _ hm))
  · have hnew : h.refs h.length = 0 := by
      refine Nat.eq_zero_of_not_pos fun hp => ?_
      obtain ⟨o, ho, hb⟩ : ∃ o ∈ h, 0 < countIn (.ref h.length) o := by
        refine Classical.byContradiction fun hn => ?_
        have : (h.map (countIn (.ref h.length))).sum = 0 := by
          rw [List.sum_eq_zero_iff_forall_eq_nat]
          intro n hn'
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hn'
          exact Nat.eq_zero_of_not_pos fun hp => hn ⟨o, ho, hp⟩
        exact absurd hp (by simp only [Heap.refs]; omega)
      obtain ⟨a, ha, he⟩ := List.getElem_of_mem ho
      cases o with
      | none => simp [countIn] at hb
      | some d =>
        have := g.made a d (Heap.cell?_eq_some.2 (List.getElem?_eq_some_iff.2 ⟨ha, he⟩)) h.length
          (List.count_pos_iff.1 hb)
        omega
    rw [Heap.refs_append]
    rcases Heap.cell?_append hc with hc | ⟨rfl, hc'⟩
    · have hne : h.length ≠ a := by have := Heap.cell?_lt hc; omega
      have := g.counts a c hc
      simp only [roots_append] at this
      simpa [roots_cons, hne, countIn, roots, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using this
    · obtain rfl := Option.some.inj hc'
      right
      have h₁ : roots is h.length = 0 := Nat.eq_zero_of_not_pos fun hp => by
        obtain ⟨p, hm, he⟩ := List.mem_map.1 (List.count_pos_iff.1 hp)
        have := g.lt (List.mem_append_left _ hm) he
        omega
      have h₂ : roots ps h.length = 0 := Nat.eq_zero_of_not_pos fun hp => by
        obtain ⟨p, hm, he⟩ := List.mem_map.1 (List.count_pos_iff.1 hp)
        have := g.lt (List.mem_append_right _ hm) he
        omega
      have h₃ : (is.map (·.1)).count (.ref h.length) = 0 := h₁
      simp [roots_cons, hnew, h₂, countIn, h₃]
  · rw [List.length_append]
    rcases Heap.cell?_append hc with hc | ⟨_, hc⟩
    · have := g.made a c hc b hb
      simp; omega
    · cases hc
      obtain ⟨p, hm, he⟩ := List.mem_map.1 hb
      have := g.lt (List.mem_append_left _ hm) he
      simp; omega

end Builds

end Stilt
