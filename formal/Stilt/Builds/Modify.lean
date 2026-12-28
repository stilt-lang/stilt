import Stilt.Builds.Release

/-!
# Writes inside a list

A write at a path tests each list on the way from the variable's, outermost first, and copies
those that something else holds; then it changes the last in place. With the counts right, it gives
the variable the value that the write means and changes no other word's (values.independent-copies),
and afterwards each list on the path is held alone, so a write that follows it needs no test.
-/

namespace Stilt

namespace Builds

/-- Exchanges the element at `k` of the list that `w` names with `x`. -/
def swapItem (h : Heap) (w : Word) (k : Nat) (x : Word) : Heap × Word :=
  match w with
  | .num _ => (h, default)
  | .ref a =>
    match h.cell? a with
    | none => (h, default)
    | some c =>
      (h.write a (some { c with items := c.items.set k x }), c.items.getD k default)

/-- Adds `x` at the end of the list that `w` names. -/
def pushItem (h : Heap) (w : Word) (x : Word) : Heap :=
  match w with
  | .num _ => h
  | .ref a =>
    match h.cell? a with
    | none => h
    | some c => h.write a (some { c with items := c.items ++ [x] })

/-- What a write does to its last list, given how many tests are left out from there. -/
abbrev Leaf := Nat → Heap → Word → Except Stop (Heap × Word)

/-- The list that a write goes through, tested unless its test is left out. -/
def tested (skip : Nat) (h : Heap) (w : Word) : Heap × Word := if skip = 0 then own h w else (h, w)

/-- A write at a path. The element it goes into leaves its list while it is changed, as a pointer
into the list reaches it alone. -/
def Word.modify (chk : Check) (leaf : Leaf) :
    Nat → List Int64 → Heap → Word → Except Stop (Heap × Word)
  | skip, [], h, w => leaf skip h w
  | skip, i :: is, h, w =>
    match slot? i (w.items h).length with
    | none => .error (chk.stop .index)
    | some k =>
      let r := tested skip h w
      let q := swapItem r.1 r.2 k default
      match Word.modify chk leaf (skip - 1) is q.1 q.2 with
      | .ok s => .ok ((swapItem s.1 r.2 k s.2).1, r.2)
      | .error e => .error e

theorem count_set (ws : List Word) (k : Nat) (x w : Word) (hk : k < ws.length) :
    (ws.set k x).count w + (if ws.getD k default = w then 1 else 0) =
      ws.count w + if x = w then 1 else 0 := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero => simp [List.count_cons]; omega
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.set_cons_succ, List.count_cons, List.getD_cons_succ]
      omega

/-- A list held alone may exchange an element with a word that code holds: each stands for what
it did, and so does every other word. -/
theorem Good.swap {h : Heap} {ps : List Pair} {a k : Nat} {x : Word} {u : Val} {vs : List Val}
    (g : Good h ((x, u) :: (.ref a, .list vs) :: ps)) (hs : Sole h (.ref a) [])
    (hk : k < vs.length) :
    Good (swapItem h (.ref a) k x).1 (((swapItem h (.ref a) k x).2, vs.getD k default) ::
        (.ref a, .list (vs.set k u)) :: ps) ∧
      Keeps h (swapItem h (.ref a) k x).1 ((x, u) :: ps) ∧
      Sole (swapItem h (.ref a) k x).1 (.ref a) [] ∧
      (swapItem h (.ref a) k x).2 = ((Word.ref a).items h).getD k default ∧
      (∀ is, Sole h (swapItem h (.ref a) k x).2 is →
        Sole (swapItem h (.ref a) k x).1 (swapItem h (.ref a) k x).2 is) ∧
      ((Word.ref a).items (swapItem h (.ref a) k x).1).length = vs.length ∧
      ∀ i is, (slot? i vs.length ≠ some k → Sole h (.ref a) (i :: is) →
          Sole (swapItem h (.ref a) k x).1 (.ref a) (i :: is)) ∧
        (slot? i vs.length = some k → Sole (swapItem h (.ref a) k x).1 x is →
          Sole (swapItem h (.ref a) k x).1 (.ref a) (i :: is)) := by
  obtain ⟨c, hc, h1⟩ := hs
  obtain ⟨c', vs', hc', hv, hlen, hall⟩ := (g.reads (.ref a, .list vs) (by simp)).items
  rw [hc] at hc'; cases hc'; cases hv
  have ga := g.perm (List.Perm.swap _ _ _)
  obtain ⟨hr0, hroot⟩ := ga.sole hc h1
  have he : swapItem h (.ref a) k x =
      (h.write a (some { c with items := c.items.set k x }), c.items.getD k default) := by
    simp [swapItem, hc]
  rw [he]
  simp only
  have hoff : ∀ b, b ≠ a → (h.write a (some { c with items := c.items.set k x })).cell? b =
      h.cell? b := fun b hb => Heap.cell?_write_ne hb _
  have hkeep := ga.elsewhere hc h1 hoff
  have hnew := Heap.cell?_write_same hc (some { c with items := c.items.set k x })
  have hitem : ∀ j, j < c.items.length → c.items.getD j default ≠ .ref a := fun j hj he =>
    Heap.not_mem_of_refs hr0 hc (he ▸ getD_mem hj)
  have hread : ∀ j, j < vs.length →
      Reads (h.write a (some { c with items := c.items.set k x })) (c.items.getD j default)
        (vs.getD j default) := fun j hj =>
    (hall j hj).elsewhere (hitem j (by omega)) hr0 hoff
  have hx := (hkeep _ List.mem_cons_self).1 _ (g.reads (x, u) List.mem_cons_self)
  have hsole : ∀ j is, j < c.items.length → Sole h (c.items.getD j default) is →
      Sole (h.write a (some { c with items := c.items.set k x })) (c.items.getD j default) is :=
    fun j is hj hs => hs.of_parent (hitem j hj)
      (fun _ _ hd _ => Heap.not_mem_of_refs hr0 hd) hoff
  refine ⟨g.write hc (fun q hm => ?_) (fun b hb => ?_) (fun d hd => ?_) (fun d hd b hb => ?_),
    hkeep, ⟨_, hnew, h1⟩, by simp [Word.items, hc], fun is => hsole k is (by omega),
    by simp [Word.items, hnew, hlen], fun i is => ⟨fun hne hs => ?_, fun hi hs => ?_⟩⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact hread k hk
    rcases List.mem_cons.1 hm with rfl | hm
    · refine .list hnew (by simp [hlen]) fun j hj => ?_
      have hj' : j < vs.length := by simpa using hj
      by_cases hjk : k = j
      · subst hjk
        simpa [List.getD_eq_getElem?_getD, hj', hlen] using hx
      · have := hread j hj'
        simpa [List.getD_eq_getElem?_getD, List.getElem?_set, hjk] using this
    · exact (hkeep q (List.mem_cons_of_mem _ hm)).1 _ (g.reads q (by simp [hm]))
  · have := count_set c.items k x (.ref b) (by omega)
    simp only [countIn, roots_cons, Word.ref.injEq, Ne.symm hb, ite_false]
    omega
  · cases hd
    have h₁ := Heap.refs_write hc (some { c with items := c.items.set k x }) a
    have h₂ := count_set c.items k x (.ref a) (by omega)
    have h₃ : x ≠ .ref a := hroot _ List.mem_cons_self
    have h₄ := g.counts a c hc
    simp only [countIn, roots_cons, ite_true, h₃, ite_false, hitem k (by omega)] at h₁ h₂ h₄ ⊢
    omega
  · cases hd
    rcases List.mem_or_eq_of_mem_set hb with hb | hb
    · exact g.made a c hc b hb
    · exact g.lt List.mem_cons_self hb.symm
  · obtain ⟨d, j, hd, _, hj, hs⟩ := hs
    rw [hc] at hd; cases hd
    have hjk : k ≠ j := fun he => hne (by rw [← hlen, hj, he])
    refine ⟨_, j, hnew, h1, by simpa using hj, ?_⟩
    have := hsole j is (slot?_lt hj) hs
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set, hjk] using this
  · refine ⟨_, k, hnew, h1, by simpa [hlen] using hi, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hlen, hk] using hs

/-- A list held alone may take a word that code holds at its end. -/
theorem Good.pushItem {h : Heap} {ps : List Pair} {a : Nat} {x : Word} {u : Val} {vs : List Val}
    (g : Good h ((.ref a, .list vs) :: (x, u) :: ps)) (hs : Sole h (.ref a) []) :
    Good (pushItem h (.ref a) x) ((.ref a, .list (vs ++ [u])) :: ps) ∧
      Keeps h (pushItem h (.ref a) x) ((x, u) :: ps) ∧
      ∀ is, Sole h (.ref a) is → Sole (pushItem h (.ref a) x) (.ref a) is := by
  obtain ⟨c, hc, h1⟩ := hs
  obtain ⟨c', vs', hc', hv, hlen, hall⟩ := (g.reads _ List.mem_cons_self).items
  rw [hc] at hc'; cases hc'; cases hv
  obtain ⟨hr0, hroot⟩ := g.sole hc h1
  have he : Builds.pushItem h (.ref a) x = h.write a (some { c with items := c.items ++ [x] }) := by
    simp [Builds.pushItem, hc]
  rw [he]
  have hoff : ∀ b, b ≠ a → (h.write a (some { c with items := c.items ++ [x] })).cell? b =
      h.cell? b := fun b hb => Heap.cell?_write_ne hb _
  have hkeep := g.elsewhere hc h1 hoff
  have hnew := Heap.cell?_write_same hc (some { c with items := c.items ++ [x] })
  have hitem : ∀ j, j < c.items.length → c.items.getD j default ≠ .ref a := fun j hj he =>
    Heap.not_mem_of_refs hr0 hc (he ▸ getD_mem hj)
  have hx := (hkeep _ List.mem_cons_self).1 _ (g.reads (x, u) (by simp))
  refine ⟨g.write hc (fun q hm => ?_) (fun b hb => ?_) (fun d hd => ?_) (fun d hd b hb => ?_),
    hkeep, fun is hs => ?_⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · refine .list hnew (by simp [hlen]) fun j hj => ?_
      have hj' : j < vs.length + 1 := by simpa using hj
      by_cases hjl : j < vs.length
      · have := (hall j hjl).elsewhere (hitem j (by omega)) hr0 hoff
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hjl, hlen] using this
      · obtain rfl : j = vs.length := by omega
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hlen] using hx
    · exact (hkeep q (List.mem_cons_of_mem _ hm)).1 _ (g.reads q (by simp [hm]))
  · simp only [countIn, List.count_append, List.count_cons, List.count_nil, roots_cons,
      beq_iff_eq, Word.ref.injEq, Ne.symm hb, ite_false]
    omega
  · cases hd
    have h₁ := Heap.refs_write hc (some { c with items := c.items ++ [x] }) a
    have h₃ : x ≠ .ref a := hroot _ List.mem_cons_self
    have h₄ := g.counts a c hc
    simp only [countIn, List.count_append, List.count_cons, List.count_nil, roots_cons, ite_true,
      beq_iff_eq, h₃, ite_false] at h₁ h₄ ⊢
    omega
  · cases hd
    rcases List.mem_append.1 hb with hb | hb
    · exact g.made a c hc b hb
    · exact g.lt (p := (x, u)) (by simp) (List.mem_singleton.1 hb).symm
  · cases is with
    | nil => exact ⟨_, hnew, h1⟩
    | cons i is =>
      obtain ⟨d, j, hd, _, hj, hs⟩ := hs
      rw [hc] at hd; cases hd
      have hjl := slot?_lt hj
      have hs' := hs.of_parent (h' := h.write a (some { c with items := c.items ++ [x] }))
        (hitem j hjl) (fun _ _ hd _ => Heap.not_mem_of_refs hr0 hd) hoff
      refine ⟨_, j, hnew, h1, ?_, ?_⟩
      · unfold slot? at hj ⊢
        simp only [List.length_append, List.length_singleton]
        split at hj
        · rw [ite_eq_left (by omega)]; exact hj
        · cases hj
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hjl] using hs'

end Builds

end Stilt
