import Stilt.Builds.Modify

/-!
# Writes at a path

A write at a path is the same over the heap as over values (`modify_agrees`), and leaving out the
tests of lists that are held alone changes nothing of it (`modify_skip`). `leafOk` says what a
write must do to its last list; the three that code makes are a store, a push and the test alone.
-/

namespace Stilt

namespace Builds

/-- What a write to the last list of a path must do: what `leafV` does to its value, with the words
of `q` used up, and, when `keep`, leave the list held alone and lose nothing that it reached
alone. -/
def LeafOk (q : List Pair) (keep : Prop) (leafV : Val → Except Stop Val) (leaf : Leaf) : Prop :=
  ∀ h w v ps, Good h ((w, v) :: (q ++ ps)) →
    match leafV v with
    | .ok v' => ∃ h' w', leaf 0 h w = .ok (h', w') ∧ Good h' ((w', v') :: ps) ∧ Keeps h h' ps ∧
        (keep → Sole h' w' [] ∧ ∀ js, Sole h w js → Sole h' w' js)
    | .error e => leaf 0 h w = .error e

theorem take_succ_cons {α : Type} (i : α) (is : List α) (m : Nat) :
    (i :: is).take (m + 1) = i :: is.take m := rfl

/-- **A write at a path does over the heap what it means over values**, and leaves each list on
the path held alone. -/
theorem modify_agrees {q : List Pair} {keep : Prop} {leafV : Val → Except Stop Val} {leaf : Leaf}
    {chk : Check} (hl : LeafOk q keep leafV leaf) (is : List Int64) (h : Heap) (w : Word) (v : Val)
    (ps : List Pair) (g : Good h ((w, v) :: (q ++ ps))) :
    match Val.modify chk leafV is v with
    | .ok v' => ∃ h' w', Word.modify chk leaf 0 is h w = .ok (h', w') ∧ Good h' ((w', v') :: ps) ∧
        Keeps h h' ps ∧ (∀ m, m < is.length → Sole h' w' (is.take m)) ∧ (keep → Sole h' w' is) ∧
        ∀ js, keep ∨ js.length < is.length → Sole h w js → Sole h' w' js
    | .error e => Word.modify chk leaf 0 is h w = .error e := by
  induction is generalizing h w v ps with
  | nil =>
    have := hl h w v ps g
    simp only [Val.modify, Word.modify]
    cases hv : leafV v with
    | error e => rw [hv] at this; exact this
    | ok v' =>
      rw [hv] at this
      obtain ⟨h', w', hm, g', hk, hs⟩ := this
      exact ⟨h', w', hm, g', hk, fun m hm => absurd hm (Nat.not_lt_zero m), fun hk => (hs hk).1,
        fun js hj hs' => (hs (hj.resolve_right (Nat.not_lt_zero _))).2 js hs'⟩
  | cons i is ih =>
    obtain ⟨hlen, _⟩ := (g.reads _ List.mem_cons_self).items_eq
    simp only [Val.modify, Word.modify, hlen]
    cases hk : slot? i v.items.length with
    | none => rfl
    | some k =>
      have hkl := slot?_lt hk
      obtain ⟨a, hw, g₁, hk₁, hs₁, hown⟩ := g.own
      simp only [tested, ite_true]
      rw [hw]
      obtain ⟨g₂, hk₂, hs₂, he₂, hi₂, hl₂, hp₂⟩ :=
        (g₁.addNum 0).swap (k := k) hs₁ hkl
      -- The element, out of its list, with the words of `q` before the list it came from.
      have g₂' := g₂.perm (qs := (_, v.items.getD k default) :: (q ++
        (Word.ref a, Val.list (v.items.set k (.num 0))) :: ps)) (by
          refine List.Perm.cons _ ?_
          exact List.perm_middle.symm)
      have := ih _ _ _ _ g₂'
      change (match Val.modify chk leafV is (v.items.getD k default) with
        | .ok v' => ∃ h' w', Word.modify chk leaf 0 is
            (swapItem (own h w).1 (.ref a) k (.num 0)).1
            (swapItem (own h w).1 (.ref a) k (.num 0)).2 = .ok (h', w') ∧ _
        | .error e => _) at this
      change (match (match Val.modify chk leafV is (v.items.getD k default) with
        | .ok w => Except.ok (Val.list (v.items.set k w))
        | .error e => .error e) with
        | .ok v' => ∃ h' w', (match Word.modify chk leaf 0 is
            (swapItem (own h w).1 (.ref a) k (.num 0)).1
            (swapItem (own h w).1 (.ref a) k (.num 0)).2 with
          | .ok s => Except.ok ((swapItem s.1 (.ref a) k s.2).1, Word.ref a)
          | .error e => .error e) = .ok (h', w') ∧ _
        | .error e => (match Word.modify chk leaf 0 is
            (swapItem (own h w).1 (.ref a) k (.num 0)).1
            (swapItem (own h w).1 (.ref a) k (.num 0)).2 with
          | .ok s => Except.ok ((swapItem s.1 (.ref a) k s.2).1, Word.ref a)
          | .error e => .error e) = .error e)
      cases hv : Val.modify chk leafV is (v.items.getD k default) with
      | error e => rw [hv] at this; simp only [this]
      | ok u =>
        rw [hv] at this
        obtain ⟨h₃, e, hm, g₃, hk₃, hpre, hall, hkept⟩ := this
        have hs₃ : Sole h₃ (.ref a) [] := (hk₃ _ List.mem_cons_self).2 [] hs₂
        obtain ⟨g₄, hk₄, hs₄, he₄, _, _, hp₄⟩ := g₃.swap (k := k) hs₃ (by simpa using hkl)
        have hset : (v.items.set k (.num 0)).getD k default = .num 0 := by
          simp [List.getD_eq_getElem?_getD, hkl]
        rw [hset, List.set_set] at g₄
        have hz : (swapItem h₃ (.ref a) k e).2 = .num 0 := by
          have := g₄.reads _ List.mem_cons_self
          generalize (swapItem h₃ (.ref a) k e).2 = z at this
          cases this; rfl
        rw [hz] at g₄
        have hlen₃ : (v.items.set k (.num 0)).length = v.items.length := by simp
        rw [hlen₃] at hp₄
        have hkall : Keeps h (swapItem h₃ (.ref a) k e).1 ps :=
          ((hk₁.sub fun p hm => List.mem_append_right _ hm).trans
            (hk₂.sub fun p hm => by simp [hm])).trans
            ((hk₃.sub fun p hm => List.mem_cons_of_mem _ hm).trans
              (hk₄.sub fun p hm => List.mem_cons_of_mem _ hm))
        have he' : ∀ js, Sole h₃ e js → Sole (swapItem h₃ (.ref a) k e).1 e js := fun js hs =>
          (hk₄ _ List.mem_cons_self).2 js hs
        simp only [hm]
        refine ⟨_, _, rfl, g₄.dropNum, hkall, fun m hm' => ?_, fun hk' => ?_, fun js hj hs => ?_⟩
        · cases m with
          | zero => exact hs₄
          | succ m =>
            rw [take_succ_cons]
            exact (hp₄ i _).2 hk (he' _ (hpre m (by simpa using hm')))
        · exact (hp₄ i _).2 hk (he' _ (hall hk'))
        · cases js with
          | nil => exact hs₄
          | cons j js =>
            have howneq := hown _ hs
            have hwa : w = .ref a := by rw [howneq] at hw; exact hw
            subst hwa
            rw [howneq] at hp₂ hi₂ he₂ hk₃ hkept
            by_cases hjk : slot? j v.items.length = some k
            · refine (hp₄ j _).2 hjk (he' _ (hkept js (hj.imp id fun hj => by simpa using hj) ?_))
              refine hi₂ _ ?_
              obtain ⟨d, l, hd, _, hl', hs'⟩ := hs
              have : l = k := by
                have hd' : ((Word.ref a).items h).length = v.items.length := hlen
                simp only [Word.items, hd, Option.map_some, Option.getD_some] at hd'
                rw [hd', hjk] at hl'; exact (Option.some.inj hl').symm
              subst this
              rw [he₂]
              simpa [Word.items, hd] using hs'
            · exact (hp₄ j _).1 hjk ((hk₃ _ List.mem_cons_self).2 _ ((hp₂ j js).1 hjk hs))

/-- The tests that a write may leave out: none, or those of lists held alone. -/
def Skips (h : Heap) (w : Word) (skip : Nat) (is : List Int64) : Prop :=
  skip = 0 ∨ Sole h w (is.take (skip - 1))

/-- **Leaving out the tests of lists that are held alone changes nothing**, since each would have
found its list held alone. -/
theorem modify_skip {chk : Check} {leaf : Leaf}
    (hl : ∀ skip h w v ps, Good h ((w, v) :: ps) → Skips h w skip [] → leaf skip h w = leaf 0 h w)
    (is : List Int64) (skip : Nat) (h : Heap) (w : Word) (v : Val) (ps : List Pair)
    (g : Good h ((w, v) :: ps)) (hs : Skips h w skip is) :
    Word.modify chk leaf skip is h w = Word.modify chk leaf 0 is h w := by
  induction is generalizing skip h w v ps with
  | nil => simp only [Word.modify]; exact hl skip h w v ps g (by simpa [Skips] using hs)
  | cons i is ih =>
    cases skip with
    | zero => rfl
    | succ m =>
      have hs : Sole h w ((i :: is).take m) := by simpa [Skips] using hs
      simp only [Word.modify]
      obtain ⟨hlen, _⟩ := (g.reads _ List.mem_cons_self).items_eq
      cases hk : slot? i (w.items h).length with
      | none => rfl
      | some k =>
        obtain ⟨a, hw, _, _, hs₁, hown⟩ := g.own
        have howneq := hown _ hs
        have hwa : w = .ref a := by rw [howneq] at hw; exact hw
        subst hwa
        rw [howneq] at hs₁
        have hkl : k < v.items.length := hlen ▸ slot?_lt hk
        have hlist : v = .list v.items := by
          obtain ⟨_, vs, _, rfl, _⟩ := (g.reads _ List.mem_cons_self).items; rfl
        have g' : Good h ((.ref a, .list v.items) :: ps) := hlist ▸ g
        obtain ⟨g₂, _, _, he₂, hi₂, _, _⟩ := (g'.addNum 0).swap (k := k) hs₁ hkl
        have htest : tested (m + 1) h (.ref a) = tested 0 h (.ref a) := by
          simp [tested, howneq]
        simp only [htest, Nat.add_sub_cancel, Nat.zero_sub]
        have : tested 0 h (.ref a) = (h, .ref a) := by simp [tested, howneq]
        rw [this]
        have hskip : Skips (swapItem h (.ref a) k default).1 (swapItem h (.ref a) k default).2
            m is := by
          cases m with
          | zero => exact .inl rfl
          | succ m =>
            refine .inr (hi₂ _ ?_)
            rw [take_succ_cons] at hs
            obtain ⟨d, l, hd, _, hl', hs'⟩ := hs
            rw [he₂]
            simp only [Word.items, hd, Option.map_some, Option.getD_some] at hk ⊢
            rw [hl'] at hk; cases hk
            simpa using hs'
        have hih := ih m _ _ _ _ g₂ hskip
        dsimp only
        rw [show (default : Word) = .num 0 from rfl, hih]

/-! ## The writes that code makes -/

/-- A store: the element's word goes in, and the one that was there is released. -/
def storeLeaf (new : Word) : Leaf := fun _ h old => .ok (release h [old], new)

/-- A push: the list, tested, gains the word. -/
def pushLeaf (new : Word) : Leaf := fun skip h w =>
  let r := tested skip h w
  .ok (pushItem r.1 r.2 new, r.2)

/-- The test alone, which needs a list. -/
def uniqueLeaf : Leaf := fun _ h w =>
  match w with
  | .num _ => .error .fault
  | .ref a => .ok (own h (.ref a))

theorem storeLeaf_ok (new : Word) (u : Val) :
    LeafOk [(new, u)] False (fun _ => .ok u) (storeLeaf new) := by
  intro h w v ps g
  obtain ⟨g', hk⟩ := Good.release (rs := [(w, v)]) (ps := (new, u) :: ps) g
  exact ⟨_, _, rfl, g', hk.sub fun p hm => List.mem_cons_of_mem _ hm, False.elim⟩

theorem pushLeaf_ok (new : Word) (u : Val) :
    LeafOk [(new, u)] True (Val.push u) (pushLeaf new) := by
  intro h w v ps g
  obtain ⟨a, hw, g₁, hk₁, hs₁, hown⟩ := g.own
  obtain ⟨g₂, hk₂, hs₂⟩ := Good.pushItem (x := new) (u := u) g₁ hs₁
  refine ⟨_, _, by simp only [pushLeaf, tested, ite_true]; rw [hw], g₂,
    (hk₁.sub fun p hm => List.mem_cons_of_mem _ hm).trans
      (hk₂.sub fun p hm => List.mem_cons_of_mem _ hm), fun _ => ⟨hs₂ [] hs₁, fun js hs => ?_⟩⟩
  have := hown _ hs
  rw [this] at hw hs₂ ⊢
  subst hw
  exact hs₂ js hs

theorem uniqueLeaf_ok : LeafOk [] True Val.same uniqueLeaf := by
  intro h w v ps g
  cases w with
  | num n =>
    cases (g.reads _ List.mem_cons_self).ofNum
    rfl
  | ref a =>
    obtain ⟨c, vs, _, rfl, _⟩ := (g.reads _ List.mem_cons_self).items
    obtain ⟨b, hw, g₁, hk₁, hs₁, hown⟩ := g.own
    refine ⟨(own h (.ref a)).1, (own h (.ref a)).2, rfl, by rw [hw]; exact g₁, hk₁,
      fun _ => ⟨by rw [hw]; exact hs₁, fun js hs => ?_⟩⟩
    rw [hown _ hs]; exact hs

theorem pushLeaf_skip (new : Word) (skip : Nat) (h : Heap) (w : Word) (v : Val) (ps : List Pair)
    (g : Good h ((w, v) :: ps)) (hs : Skips h w skip []) :
    pushLeaf new skip h w = pushLeaf new 0 h w := by
  rcases hs with rfl | hs
  · rfl
  · obtain ⟨_, _, _, _, _, hown⟩ := g.own
    have : tested skip h w = tested 0 h w := by simp [tested, hown _ hs]
    simp [pushLeaf, this]

end Builds

end Stilt
