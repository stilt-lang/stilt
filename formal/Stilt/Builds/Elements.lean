import Stilt.Builds.Frames

/-!
# Elements that code copies

A copy of an element counts one reference more to it, so the list that holds it is still held
alone, and the element isn't.
-/

namespace Stilt

namespace Builds

/-- The word at a path of a list is `e`. -/
def At (h : Heap) : List Int64 → Word → Word → Prop
  | [], w, e => w = e
  | i :: is, w, e =>
    ∃ k, slot? i (w.items h).length = some k ∧ At h is ((w.items h).getD k default) e

theorem slot?_zero (i : Int64) : slot? i 0 = none := by
  unfold slot?; rw [ite_eq_right (by omega)]

/-- **Reading at a path gives the word of the value there**, or stops as the value's reading
does. -/
theorem look_agrees {h : Heap} (chk : Check) (is : List Int64) {w : Word} {v : Val}
    (hr : Reads h w v) :
    match Val.look chk is v with
    | .ok u => ∃ e, Word.look h chk is w = .ok e ∧ Reads h e u ∧ At h is w e
    | .error e => Word.look h chk is w = .error e := by
  induction is generalizing w v with
  | nil => exact ⟨w, rfl, hr, rfl⟩
  | cons i is ih =>
    obtain ⟨hlen, hall⟩ := hr.items_eq
    simp only [Val.look, Word.look, hlen]
    cases hk : slot? i v.items.length with
    | none => rfl
    | some k =>
      have := ih (hall k (slot?_lt hk))
      simp only
      cases hv : Val.look chk is (v.items.getD k default) with
      | error e => rw [hv] at this; exact this
      | ok u =>
        rw [hv] at this
        obtain ⟨e, he, hr', ha⟩ := this
        exact ⟨e, he, hr', k, by rw [hlen]; exact hk, ha⟩

theorem At.num {h : Heap} {is : List Int64} {n : Int64} {a : Nat}
    (ha : At h is (.num n) (.ref a)) : False := by
  cases is with
  | nil => cases ha
  | cons i is =>
    obtain ⟨k, hk, _⟩ := ha
    simp only [Word.items, List.length_nil, slot?_zero] at hk
    cases hk

/-- One step of a path goes from a list to one of its elements. -/
theorem At.step {h : Heap} {i : Int64} {is : List Int64} {b : Nat} {e : Word}
    (ha : At h (i :: is) (.ref b) e) :
    ∃ c k, h.cell? b = some c ∧ slot? i c.items.length = some k ∧
      c.items.getD k default ∈ c.items ∧ At h is (c.items.getD k default) e := by
  obtain ⟨k, hk, ha⟩ := ha
  cases hc : h.cell? b with
  | none =>
    simp only [Word.items, hc, Option.map_none, Option.getD_none, List.length_nil,
      slot?_zero] at hk
    cases hk
  | some c =>
    simp only [Word.items, hc, Option.map_some, Option.getD_some] at hk ha
    exact ⟨c, k, rfl, hk, getD_mem (slot?_lt hk), ha⟩

/-- What no other word reaches alone, no other word reaches alone further down. -/
theorem Clear.at {h : Heap} {ps qs : List Pair} (g : Good h qs) (hq : ∀ p ∈ ps, p ∈ qs)
    {is : List Int64} {a b : Nat} (hc : Clear h ps b) (ha : At h is (.ref b) (.ref a)) :
    Clear h ps a := by
  induction is generalizing b with
  | nil => cases ha; exact hc
  | cons i is ih =>
    obtain ⟨c, k, hcell, _, hm, ha⟩ := ha.step
    generalize c.items.getD k default = w at hm ha
    cases w with
    | num n => exact ha.num.elim
    | ref b' => exact ih (g.clear_item hq hc hcell hm) ha

theorem At.snoc {h : Heap} {is : List Int64} {i : Int64} {w e : Word}
    (ha : At h (is ++ [i]) w e) : ∃ b c, At h is w (.ref b) ∧ h.cell? b = some c ∧ e ∈ c.items := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n =>
      obtain ⟨k, hk, _⟩ := ha
      simp only [Word.items, List.length_nil, slot?_zero] at hk
      cases hk
    | ref b =>
      obtain ⟨c, k, hc, _, hm, ha⟩ := At.step ha
      exact ⟨b, c, rfl, hc, (show _ = e from ha) ▸ hm⟩
  | cons j is ih =>
    obtain ⟨k, hk, ha⟩ := ha
    obtain ⟨b, c, hb, hc, hm⟩ := ih ha
    exact ⟨b, c, ⟨k, hk, hb⟩, hc, hm⟩

theorem On.at {h : Heap} {b : Nat} {js : List Int64} {w : Word} (ho : On h b w js) :
    ∃ js₁ js₂, js = js₁ ++ js₂ ∧ At h js₁ w (.ref b) := by
  induction js generalizing w with
  | nil =>
    cases w with
    | num n => exact ho.elim
    | ref a => cases ho; exact ⟨[], [], rfl, rfl⟩
  | cons j js ih =>
    cases w with
    | num n => exact ho.elim
    | ref a =>
      rcases ho with rfl | ⟨c, k, hc, hk, ho⟩
      · exact ⟨[], j :: js, rfl, rfl⟩
      · obtain ⟨js₁, js₂, rfl, ha⟩ := ih ho
        exact ⟨j :: js₁, js₂, rfl, k, by simpa [Word.items, hc] using hk,
          by simpa [Word.items, hc] using ha⟩

theorem Sole.at {h : Heap} {js : List Int64} {w : Word} {b : Nat} (hs : Sole h w js)
    (ha : At h js w (.ref b)) : ∃ c, h.cell? b = some c ∧ c.rc = 1 := by
  induction js generalizing w with
  | nil => cases ha; exact hs
  | cons j js ih =>
    cases w with
    | num n => exact ha.num.elim
    | ref a =>
      obtain ⟨c, k, hc, _, hk, hs⟩ := hs
      obtain ⟨c', k', hc', hk', _, ha⟩ := ha.step
      rw [hc] at hc'; cases hc'
      rw [hk] at hk'; cases hk'
      exact ih hs ha

/-- A list held alone along a path is at one depth only. -/
theorem Good.depth {h : Heap} {w : Word} {v : Val} {ps : List Pair} (g : Good h ((w, v) :: ps))
    (n : Nat) : ∀ (js is : List Int64) (b : Nat), js.length = n → Sole h w js →
      At h js w (.ref b) → At h is w (.ref b) → is.length = js.length := by
  induction n with
  | zero =>
    intro js is b hn hs hj hi
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    rcases List.eq_nil_or_concat is with rfl | ⟨is, i, rfl⟩
    · rfl
    · cases hj
      obtain ⟨c, hc, h1⟩ := hs
      obtain ⟨_, _, _, hc', hm⟩ := (List.concat_eq_append ▸ hi).snoc
      exact absurd hm (Heap.not_mem_of_refs (g.sole hc h1).1 hc')
  | succ n ih =>
    intro js is b hn hs hj hi
    obtain ⟨cb, hcb, h1⟩ := hs.at hj
    rcases List.eq_nil_or_concat js with rfl | ⟨js, j, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hn hs hj ⊢
    obtain ⟨a, c, hja, hc, hm⟩ := hj.snoc
    rcases List.eq_nil_or_concat is with rfl | ⟨is, i, rfl⟩
    · cases hi
      exact absurd hm (Heap.not_mem_of_refs (g.sole hcb h1).1 hc)
    rw [List.concat_eq_append] at hi ⊢
    obtain ⟨a', c', hia, hc', hm'⟩ := hi.snoc
    by_cases hne : a = a'
    · subst hne
      have := ih js is a (by simpa using hn) hs.prefix hja hia
      simp [this]
    · have := Heap.two_refs hne hc hc' hm hm'
      have := g.counts b cb hcb
      omega

/-- **A copy of an element leaves the lists above it held alone.** -/
theorem Good.dup_above {h : Heap} {w e : Word} {v : Val} {ps : List Pair}
    (g : Good h ((w, v) :: ps)) {js is : List Int64} (hs : Sole h w js)
    (hlen : js.length < is.length) (ha : At h is w e) : Sole (Builds.dup h e) w js := by
  cases e with
  | num n => exact hs
  | ref b =>
    rcases dup_ref h b with hd | ⟨c, _, _, hd⟩
    · rw [hd]; exact hs
    · rw [hd]
      refine hs.off (b := b) (fun ho => ?_) fun a hne => Heap.cell?_write_ne hne _
      obtain ⟨js₁, js₂, rfl, hj⟩ := ho.at
      have := g.depth _ js₁ is b rfl hs.prefix hj ha
      simp at hlen
      omega

/-- What is held alone is a list. -/
theorem Sole.isList {h : Heap} (chk : Check) {is : List Int64} {w : Word} {v : Val}
    (hs : Sole h w is) (hr : Reads h w v) : ∃ vs, Val.look chk is v = .ok (.list vs) := by
  induction is generalizing w v with
  | nil =>
    cases hr with
    | num n => exact hs.elim
    | list => exact ⟨_, rfl⟩
  | cons i is ih =>
    cases hr with
    | num n => exact hs.elim
    | list hc hlen hall =>
      obtain ⟨c, k, hc', _, hk, hs⟩ := hs
      rw [hc] at hc'; cases hc'
      rw [hlen] at hk
      simp only [Val.look, Val.items, hk]
      exact ih hs (hall k (slot?_lt hk))

end Builds

end Stilt
