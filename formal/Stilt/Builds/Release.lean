import Stilt.Builds.Steps

/-!
# Releasing and testing

What a release does to a heap whose counts are right, and what the test of a write gives: the list
that a variable holds, with no other reference to it.
-/

namespace Stilt

namespace Builds

/-- The counts are right again once the list at `a` is replaced, when the references that its
elements gain or lose are those that code loses or gains. -/
theorem Good.write {h : Heap} {ps qs : List Pair} {a : Nat} {c : Cell} {o : Option Cell}
    (g : Good h ps) (hc : h.cell? a = some c) (hr : ∀ q ∈ qs, Reads (h.write a o) q.1 q.2)
    (hb : ∀ b, b ≠ a →
      countIn (.ref b) o + roots qs b = c.items.count (.ref b) + roots ps b)
    (ha : ∀ d, o = some d → d.rc = 0 ∨ d.rc = (h.write a o).refs a + roots qs a)
    (hm : ∀ d, o = some d → ∀ b, .ref b ∈ d.items → b < h.length) : Good (h.write a o) qs where
  reads := hr
  counts b d hd := by
    by_cases he : b = a
    · subst he
      rw [Heap.cell?_write_same hc] at hd
      exact ha d hd
    · rw [Heap.cell?_write_ne he] at hd
      have := Heap.refs_write hc o b
      have := hb b he
      have := g.counts b d hd
      omega
  made b d hd := by
    rw [Heap.length_write]
    by_cases he : b = a
    · subst he
      rw [Heap.cell?_write_same hc] at hd
      exact hm d hd
    · rw [Heap.cell?_write_ne he] at hd
      exact g.made b d hd

/-- The elements of a list that a word stands for, each with its value. -/
theorem zip_fst {ws : List Word} {vs : List Val} (h : ws.length = vs.length) :
    (ws.zip vs).map (·.1) = ws := List.map_fst_zip (by omega)

theorem zip_snd {ws : List Word} {vs : List Val} (h : ws.length = vs.length) :
    (ws.zip vs).map (·.2) = vs := List.map_snd_zip (by omega)

theorem zip_reads {h : Heap} {ws : List Word} {vs : List Val} (hlen : ws.length = vs.length)
    (hall : ∀ i, i < vs.length → Reads h (ws.getD i default) (vs.getD i default)) :
    ∀ p ∈ ws.zip vs, Reads h p.1 p.2 := fun p hm => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [List.length_zip] at hi
  have := hall i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem roots_zip {ws : List Word} {vs : List Val} (h : ws.length = vs.length) (b : Nat) :
    roots (ws.zip vs) b = ws.count (.ref b) := by rw [roots, zip_fst h]

/-- One reference less to a word: the heap, and the references to release next, which are those of
the list that this frees. -/
def letGo (h : Heap) : Word → Heap × List Word
  | .num _ => (h, [])
  | .ref a =>
    match h.cell? a with
    | none => (h, [])
    | some c =>
      if c.rc = 0 then (h, [])
      else if c.rc = 1 then (h.write a none, c.items)
      else (h.write a (some { c with rc := c.rc - 1 }), [])

theorem release_cons (h : Heap) (w : Word) (ws : List Word) :
    release h (w :: ws) = release (letGo h w).1 ((letGo h w).2 ++ ws) := by
  cases w with
  | num n => exact release_num h n ws
  | ref a =>
    rw [release_ref, letGo]
    cases h.cell? a with
    | none => rfl
    | some c => by_cases h0 : c.rc = 0 <;> by_cases h1 : c.rc = 1 <;> simp [h0, h1]

/-- What a release goes through gets smaller. -/
theorem letGo_size (h : Heap) (w : Word) : (letGo h w).2.length + (letGo h w).1.size = h.size := by
  cases w with
  | num n => simp [letGo]
  | ref a =>
    rw [letGo]
    split
    · simp
    · rename_i c hc
      have h₁ := Heap.size_write hc none
      have h₂ := Heap.size_write hc (some { c with rc := c.rc - 1 })
      simp only [sizeOf?] at h₁ h₂
      split
      · simp
      · split
        · simp only; omega
        · simp only [List.length_nil]; omega

/-- **One reference less keeps the counts right**, once the references of the list that this frees
are counted as code's. -/
theorem Good.letGo {h : Heap} {w : Word} {v : Val} {ps : List Pair} (g : Good h ((w, v) :: ps)) :
    ∃ vs : List Val, (Builds.letGo h w).2.length = vs.length ∧
      Good (Builds.letGo h w).1 ((Builds.letGo h w).2.zip vs ++ ps) ∧
      Keeps h (Builds.letGo h w).1 ps := by
  cases w with
  | num n => exact ⟨[], rfl, g.dropNum, .refl h ps⟩
  | ref a =>
    obtain ⟨c, vs, hc, rfl, hlen, hall⟩ := (g.reads _ List.mem_cons_self).items
    have hcount := g.counts a c hc
    simp only [roots_cons, ite_true] at hcount
    simp only [Builds.letGo, hc]
    by_cases h0 : c.rc = 0
    · simp only [h0, ite_true]
      refine ⟨[], rfl, ⟨fun p hm => g.reads p (List.mem_cons_of_mem _ hm), fun b d hd => ?_,
        g.made⟩, .refl h ps⟩
      by_cases he : a = b
      · subst he; rw [hc] at hd; cases hd; exact .inl h0
      · simpa [roots_cons, he] using g.counts b d hd
    by_cases h1 : c.rc = 1
    · simp only [h1, ite_true]
      rw [ite_eq_right (by omega)]
      have hk := g.elsewhere hc h1 (h' := h.write a none) fun b hb => Heap.cell?_write_ne hb _
      obtain ⟨hr0, _⟩ := g.sole hc h1
      refine ⟨vs, hlen, g.write hc (fun q hm => ?_) (fun b hb => ?_) (by simp) (by simp), hk⟩
      · rcases List.mem_append.1 hm with hm | hm
        · refine (zip_reads hlen hall q hm).elsewhere (fun he => ?_) hr0
            fun b hb => Heap.cell?_write_ne hb _
          exact Heap.not_mem_of_refs hr0 hc (he ▸ (List.of_mem_zip hm).1)
        · exact (hk q hm).1 _ (g.reads q (List.mem_cons_of_mem _ hm))
      · rw [roots_append, roots_zip hlen]
        simp [countIn, roots_cons, Ne.symm hb]
    · simp only [h0, h1, ite_false]
      have hmono : ∀ {w v}, Reads h w v →
          Reads (h.write a (some { c with rc := c.rc - 1 })) w v := fun hr =>
        hr.mono fun b d hd => by
          by_cases he : b = a
          · subst he; rw [hc] at hd; cases hd
            exact ⟨_, Heap.cell?_write_same hc _, rfl⟩
          · exact ⟨d, (Heap.cell?_write_ne he _).trans hd, rfl⟩
      refine ⟨[], rfl, g.write hc (fun q hm => hmono (g.reads q (List.mem_cons_of_mem _ hm)))
        (fun b hb => by simp [countIn, roots_cons, Ne.symm hb]) (fun d hd => ?_) (fun d hd => ?_),
        fun p _ => ⟨fun v hv => hmono hv, fun is hs => hs.of_ne_one (b := a)
          (fun d hd => by rw [hc] at hd; cases hd; exact h1) fun b hb =>
            Heap.cell?_write_ne hb _⟩⟩
      · cases hd
        have := Heap.refs_write hc (some { c with rc := c.rc - 1 }) a
        simp only [countIn] at this
        simp only [List.zip_nil_left, List.nil_append]
        omega
      · cases hd; exact g.made a c hc

/-- **A release keeps the counts right**: once the references `rs` are released, every other word
that code holds stands for what it did, and reaches alone what it did. -/
theorem Good.release {h : Heap} {rs ps : List Pair} (g : Good h (rs ++ ps)) :
    Good (release h (rs.map (·.1))) ps ∧ Keeps h (release h (rs.map (·.1))) ps := by
  induction hn : rs.length + h.size using Nat.strongRecOn generalizing h rs with
  | ind n ih =>
    match rs, g with
    | [], g => rw [List.map_nil, release_nil]; exact ⟨g, .refl h ps⟩
    | (w, v) :: rs, g =>
      obtain ⟨vs, hlen, g', hk⟩ := Good.letGo (ps := rs ++ ps) g
      have hs := letGo_size h w
      have := ih _ (by subst hn; simp [List.length_zip]; omega)
        (rs := (Builds.letGo h w).2.zip vs ++ rs) (g'.perm (by simp)) rfl
      rw [List.map_append, zip_fst hlen] at this
      rw [List.map_cons, release_cons]
      exact ⟨this.1, (hk.sub fun p hm => List.mem_append_right _ hm).trans this.2⟩

/-! ## The order of a release -/

theorem letGo_num (h : Heap) (n : Int64) : letGo h (.num n) = (h, []) := rfl

/-- What releasing a list does looks at that list alone. -/
theorem letGo_swap {h : Heap} {a b : Nat} (hab : a ≠ b) :
    (letGo (letGo h (.ref a)).1 (.ref b)).1 = (letGo (letGo h (.ref b)).1 (.ref a)).1 ∧
      (letGo (letGo h (.ref a)).1 (.ref b)).2 = (letGo h (.ref b)).2 := by
  have hw : ∀ a : Nat, (letGo h (.ref a)).1 = h ∨
      ∃ o, (letGo h (.ref a)).1 = h.write a o := fun a => by
    simp only [letGo]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split <;> exact .inr ⟨_, rfl⟩
  -- What the step at `b` does, from a heap that holds the same there.
  have hsame : ∀ {h h' : Heap} (b : Nat), h'.cell? b = h.cell? b →
      (letGo h' (.ref b)).2 = (letGo h (.ref b)).2 ∧ (((letGo h (.ref b)).1 = h ∧
        (letGo h' (.ref b)).1 = h') ∨ ∃ o, (letGo h (.ref b)).1 = h.write b o ∧
          (letGo h' (.ref b)).1 = h'.write b o) := by
    intro h h' b hb
    simp only [letGo, hb]
    split
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · split
      · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · split <;> exact ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  have hcell : ∀ {a b : Nat}, a ≠ b → (letGo h (.ref a)).1.cell? b = h.cell? b := by
    intro a b hab
    rcases hw a with he | ⟨o, he⟩ <;> rw [he]
    exact Heap.cell?_write_ne (Ne.symm hab) o
  obtain ⟨h₁, h₂⟩ := hsame b (hcell hab)
  obtain ⟨_, h₃⟩ := hsame a (hcell (Ne.symm hab))
  refine ⟨?_, h₁⟩
  rcases h₂ with ⟨e₁, e₂⟩ | ⟨o, e₁, e₂⟩ <;> rcases h₃ with ⟨e₃, e₄⟩ | ⟨o', e₃, e₄⟩ <;>
    rw [e₂, e₄, e₁, e₃]
  exact List.set_comm _ _ hab

/-- **The order of a release changes nothing**: the same references, released in any order, leave
the same heap. -/
theorem release_perm {h : Heap} {ws ws' : List Word} (hp : ws.Perm ws') :
    release h ws = release h ws' := by
  induction hn : ws.length + h.size using Nat.strongRecOn generalizing h ws ws' with
  | ind n ih =>
    induction hp with
    | nil => rfl
    | @cons w ws ws' hp =>
      have hs := letGo_size h w
      rw [release_cons, release_cons]
      exact ih _ (by subst hn; simp; omega) (hp.append_left _) rfl
    | @swap w w' ws =>
      -- Both orders come to the same heap, with the same references left.
      have both : ∀ x y : Word, release h (x :: y :: ws) =
          release (letGo (letGo h x).1 y).1
            ((letGo (letGo h x).1 y).2 ++ ((letGo h x).2 ++ ws)) ∨ n ≤ ws.length + 1 + h.size := by
        intro x y
        have hs := letGo_size h x
        by_cases hle : n ≤ ws.length + 1 + h.size
        · exact .inr hle
        · refine .inl ?_
          exact (release_cons h x _).trans ((ih _ (by simp; omega) List.perm_middle rfl).trans
            (release_cons _ y _))
      have hlen : n = ws.length + 2 + h.size := by subst hn; simp
      have h₁ := (both w' w).resolve_right (by omega)
      have h₂ := (both w w').resolve_right (by omega)
      by_cases he : w = w'
      · rw [he]
      cases w with
      | num k => rw [h₁, h₂]; rfl
      | ref a =>
        cases w' with
        | num k => rw [h₁, h₂]; rfl
        | ref b =>
          have hab : a ≠ b := fun h => he (by rw [h])
          obtain ⟨e₁, e₂⟩ := letGo_swap (h := h) hab
          obtain ⟨_, e₃⟩ := letGo_swap (h := h) (Ne.symm hab)
          rw [h₁, h₂, e₁, e₂, e₃]
          have hs₁ := letGo_size h (.ref a)
          have hs₂ := letGo_size (letGo h (.ref a)).1 (.ref b)
          rw [e₁, e₂] at hs₂
          exact ih _ (by simp; omega) (by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _) rfl
    | trans hp _ ih₁ ih₂ => exact (ih₁ hn).trans (ih₂ (by rw [← hp.length_eq]; exact hn))

/-- References released together, or some of them first. -/
theorem release_append (h : Heap) (ws ws' : List Word) :
    release h (ws ++ ws') = release (release h ws) ws' := by
  induction hn : ws.length + h.size using Nat.strongRecOn generalizing h ws with
  | ind n ih =>
    cases ws with
    | nil => rw [release_nil]; rfl
    | cons w ws =>
      have hs := letGo_size h w
      rw [List.cons_append, release_cons, release_cons, ← List.append_assoc]
      exact ih _ (by subst hn; simp; omega) _ _ rfl

/-- A reference more to each element of a list, whose own count isn't 1 or that code holds: no
other word that code holds loses what it stands for or reaches alone. -/
theorem Good.dupAll {h : Heap} {ps : List Pair} {a : Nat} {v : Val} {ws : List Word}
    {vs : List Val} (hlen : ws.length = vs.length) (g : Good h ((.ref a, v) :: ps))
    (hs : ∃ c, h.cell? a = some c ∧ ∀ w ∈ ws, w ∈ c.items)
    (hall : ∀ p ∈ ws.zip vs, Reads h p.1 p.2) :
    ∃ rs : List Pair, rs.Perm (ws.zip vs) ∧ Good (dupAll h ws) (rs ++ (.ref a, v) :: ps) ∧
      Keeps h (dupAll h ws) ps := by
  -- The copies made so far, `rs`, come before the reference to the list.
  suffices H : ∀ (ws : List Word) (vs : List Val) (h : Heap) (rs : List Pair),
      ws.length = vs.length → Good h (rs ++ (.ref a, v) :: ps) →
      (∃ c, h.cell? a = some c ∧ ∀ w ∈ ws, w ∈ c.items) →
      (∀ p ∈ ws.zip vs, Reads h p.1 p.2) →
      ∃ rs' : List Pair, rs'.Perm (ws.zip vs ++ rs) ∧
        Good (Builds.dupAll h ws) (rs' ++ (.ref a, v) :: ps) ∧ Keeps h (Builds.dupAll h ws) ps by
    simpa using H ws vs h [] hlen g hs hall
  intro ws
  induction ws with
  | nil => exact fun vs h rs _ g _ _ => ⟨rs, by simp, g, .refl h ps⟩
  | cons w ws ih =>
    intro vs h rs hlen g ⟨c, hc, hin⟩ hall
    cases vs with
    | nil => simp at hlen
    | cons u vs =>
      have hroot : Clear h ps a :=
        (g.perm (qs := (.ref a, v) :: (rs ++ ps)) List.perm_middle).clear_root.sub
          fun p hm => List.mem_append_right _ hm
      obtain ⟨g', hk⟩ := g.dup (ps := ps) (w := w) (v := u)
        (hall (w, u) (by simp)) fun b hb => g.clear_item (fun p hm => by simp [hm]) hroot hc
          (hb ▸ hin w (by simp))
      obtain ⟨c', hc', hi⟩ := dup_cell? (w := w) hc
      obtain ⟨rs', hp, g'', hk'⟩ := ih vs (Builds.dup h w) ((w, u) :: rs) (by simpa using hlen) g'
        ⟨c', hc', fun x hx => hi ▸ hin x (List.mem_cons_of_mem _ hx)⟩
        fun p hm => (hall p (by simp [List.zip_cons_cons, hm])).mono fun _ _ => dup_cell?
      refine ⟨rs', hp.trans ?_, g'', hk.trans hk'⟩
      simp

/-- **The test of a write gives a list that nothing else holds**, of the same elements, and changes
nothing for any other word that code holds. What the word reached alone it still does. -/
theorem Good.own {h : Heap} {ps : List Pair} {w : Word} {v : Val} (g : Good h ((w, v) :: ps)) :
    ∃ a, (own h w).2 = .ref a ∧ Good (own h w).1 ((.ref a, .list v.items) :: ps) ∧
      Keeps h (own h w).1 ps ∧ Sole (own h w).1 (.ref a) [] ∧
      ∀ is, Sole h w is → own h w = (h, w) := by
  cases w with
  | num n =>
    cases (g.reads _ List.mem_cons_self).ofNum
    obtain ⟨g', hk, hs⟩ := (g.dropNum).alloc (is := [])
    exact ⟨h.length, rfl, g', hk, hs, fun _ hs => hs.num.elim⟩
  | ref a =>
    obtain ⟨c, vs, hc, rfl, hlen, hall⟩ := (g.reads _ List.mem_cons_self).items
    by_cases h1 : c.rc = 1
    · have he : Builds.own h (.ref a) = (h, .ref a) := by simp [Builds.own, hc, h1]
      rw [he]
      exact ⟨a, rfl, g, .refl h ps, ⟨c, hc, h1⟩, fun _ _ => rfl⟩
    · obtain ⟨rs, hp, g₁, hk₁⟩ := g.dupAll hlen ⟨c, hc, fun _ => id⟩ (zip_reads hlen hall)
      have g₁' : Good (Builds.dupAll h c.items) (c.items.zip vs ++ (.ref a, .list vs) :: ps) :=
        g₁.perm (hp.append_right _)
      obtain ⟨g₂, hk₂, hs₂⟩ := g₁'.alloc
      rw [zip_fst hlen] at g₂ hk₂ hs₂
      rw [zip_snd hlen] at g₂
      have g₂' := g₂.perm (qs := [(.ref a, .list vs)] ++
        ((Builds.alloc (Builds.dupAll h c.items) c.items).2, .list vs) :: ps) (List.Perm.swap _ _ _)
      obtain ⟨g₃, hk₃⟩ := g₂'.release
      have he : Builds.own h (.ref a) =
          (Builds.release (Builds.alloc (Builds.dupAll h c.items) c.items).1 [.ref a],
            (Builds.alloc (Builds.dupAll h c.items) c.items).2) := by simp [Builds.own, hc, h1]
      rw [he]
      refine ⟨(Builds.dupAll h c.items).length, rfl, g₃, (hk₁.trans (hk₂.sub fun p hm => ?_)).trans
        (hk₃.sub fun p hm => List.mem_cons_of_mem _ hm), (hk₃ _ List.mem_cons_self).2 [] hs₂,
        fun is hs => ?_⟩
      · exact List.mem_cons_of_mem _ hm
      · have := hs.prefix (is := []) (js := is)
        obtain ⟨d, hd, hd1⟩ := this
        rw [hc] at hd; cases hd
        exact absurd hd1 h1

end Builds

end Stilt
