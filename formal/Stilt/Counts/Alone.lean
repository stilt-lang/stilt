import Stilt.Counts.Objects

/-!
# What nothing else holds

An object is **loose** when no object holds a reference to it and it is no handle's (`Loose`), and a
word is **fresh** beside others when its object is loose and none of the others is a reference to it
(`Fresh`). So a program that holds the word is the only one that reaches its object, whose count
is 1. An operation never gives out a reference to a loose object, but one that it was given
(`Mem.dup_loose` to `Mem.swap_loose`), so what holds the only reference to an object keeps it.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

/-- No object holds the one at `b`, which is no handle's. -/
structure Loose (m : Mem) (b : Nat) : Prop where
  made : b < m.heap.length
  plain : b ∉ m.handles
  free : ∀ y, ¬ Edge m.heap y b

/-- `w` is a reference to an object that nothing else holds: no object, and none of `ws`. -/
def Fresh (m : Mem) (ws : List Word) (w : Word) : Prop := ∃ b, w = .ref b ∧ Loose m b ∧ .ref b ∉ ws

variable {m m' : Mem} {σ : List Val} {ps : List Pair} {w x r : Word} {v : Val} {ws : List Word}
  {a b : Nat}

/-- An object with a count of 1, held in hand, is fresh beside what else the program holds. -/
theorem Sound.fresh {c : Cell} (s : Sound m σ ((.ref a, v) :: ps)) (hc : m.heap.cell? a = some c)
    (h1 : c.rc = 1) (ha : a ∉ m.handles) : Fresh m (words ps) (.ref a) := by
  obtain ⟨h0, hn⟩ := (show Right m.heap (.ref a :: words ps) from s.right).sole hc h1
  exact ⟨a, rfl, ⟨Heap.cell?_lt hc, ha, fun y e => by have := refs_pos.2 ⟨y, e⟩; omega⟩, hn⟩

/-- An object that is fresh has a count of 1. -/
theorem Sound.count_one (s : Sound m σ ((.ref a, v) :: ps)) (hf : Fresh m (words ps) (.ref a)) :
    ∃ c, m.heap.cell? a = some c ∧ c.rc = 1 ∧ a ∉ m.handles := by
  obtain ⟨_, he, hl, hn⟩ := hf
  injection he with he; subst he
  obtain ⟨c, hc⟩ := s.right.held a List.mem_cons_self
  have hcount := s.right.counts a c hc
  have h0 : c.rc ≠ 0 := fun hz => s.counted a ⟨c, hc, hz⟩
  have hr : m.heap.refs a = 0 := Nat.eq_zero_of_not_pos fun hp =>
    let ⟨y, e⟩ := refs_pos.1 hp; hl.free y e
  have hw := List.count_eq_zero.2 hn
  simp only [words, List.map_cons, List.count_cons_self] at hcount hw
  exact ⟨c, hc, by omega, hl.plain⟩

/-- A step whose objects hold no more than before keeps an object loose. -/
theorem Loose.shrinks (l : Loose m b) (hh : m'.handles = m.handles)
    (hl : m.heap.length ≤ m'.heap.length) (s : Shrinks m.heap m'.heap) : Loose m' b :=
  ⟨Nat.lt_of_lt_of_le l.made hl, hh ▸ l.plain, fun y e => l.free y (s.edge e)⟩

/-- A step on a memory's objects whose every object is one that was there, with the same items. -/
theorem Loose.back (l : Loose m b) (hh : m'.handles = m.handles)
    (hl : m'.heap.length = m.heap.length)
    (h : ∀ y c', m'.heap.cell? y = some c' → ∃ c, m.heap.cell? y = some c ∧ c'.items = c.items) :
    Loose m' b :=
  ⟨hl ▸ l.made, hh ▸ l.plain, fun y ⟨d, hd, hm⟩ => by
    obtain ⟨c, hc, he⟩ := h y d hd
    exact l.free y ⟨c, hc, he ▸ hm⟩⟩

theorem dup_length (h : Heap) (w : Word) : (Builds.dup h w).length = h.length := by
  cases w with
  | num n => rfl
  | ref a =>
    rcases Builds.dup_ref h a with he | ⟨c, _, _, he⟩
    · rw [he]
    · rw [he]; simp

theorem Mem.dup_loose (h : m.dup w = .ok m') (l : Loose m b) : Loose m' b := by
  cases w with
  | num n => cases h; exact l
  | ref a =>
    unfold Mem.dup at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Except.ok.injEq] at h
      subst h
      exact l.back rfl (dup_length m.heap (.ref a)) fun y d hd =>
        (dup_back (h := m.heap) (w := .ref a) hd).imp fun _ h => ⟨h.1, h.2.1⟩

theorem Mem.dupAll_loose : ∀ (ws : List Word) {m m' : Mem}, Mem.dupAll ws m = .ok m' →
    Loose m b → Loose m' b
  | [], _, _, h, l => by cases h; exact l
  | w :: ws, m, _, h, l => by
    simp only [Mem.dupAll] at h
    cases hd : m.dup w with
    | error e => simp [hd] at h
    | ok m₁ => simp only [hd] at h; exact Mem.dupAll_loose ws h (Mem.dup_loose hd l)

theorem letGo_back {h : Heap} {y : Nat} {d : Cell} (hd : (Builds.letGo h w).1.cell? y = some d) :
    ∃ c, h.cell? y = some c ∧ d.items = c.items := by
  cases w with
  | num n => exact ⟨d, hd, rfl⟩
  | ref a =>
    simp only [Builds.letGo] at hd
    split at hd
    · exact ⟨d, hd, rfl⟩
    · rename_i c hc
      have key : ∀ o : Option Cell, (∀ c', o = some c' → c'.items = c.items) →
          (h.write a o).cell? y = some d → ∃ c, h.cell? y = some c ∧ d.items = c.items := by
        intro o ho hd
        by_cases hy : y = a
        · subst hy
          rw [Heap.cell?_write_same hc] at hd
          exact ⟨c, hc, ho d hd⟩
        · rw [Heap.cell?_write_ne hy] at hd; exact ⟨d, hd, rfl⟩
      split at hd
      · exact ⟨d, hd, rfl⟩
      · split at hd
        · exact key none (by simp) hd
        · exact key _ (by simp) hd

theorem Mem.dropN_loose : ∀ (n : Nat) {m m' : Mem} (ws : List Word), Mem.dropN n m ws = .ok m' →
    Loose m b → Loose m' b
  | 0, _, _, _, h, l => by cases h; exact l
  | _ + 1, _, _, [], h, l => by cases h; exact l
  | n + 1, _, _, .num _ :: ws, h, l => Mem.dropN_loose n ws h l
  | n + 1, m, _, .ref a :: ws, h, l => by
    simp only [Mem.dropN] at h
    split at h
    · cases h
    · exact Mem.dropN_loose n _ h (l.back rfl (letGo_length _ _) fun y d hd => letGo_back hd)

/-- A release gives out nothing. -/
theorem Mem.drop_loose (h : m.drop ws = .ok m') (l : Loose m b) : Loose m' b :=
  Mem.dropN_loose _ _ h l

theorem push_loose {c : Cell} {H : List Nat} (l : Loose m b) (hw : .ref b ∉ c.items)
    (hH : ∀ a ∈ H, a ∈ m.handles ∨ a = m.heap.length) :
    Loose ⟨m.heap ++ [some c], H, m.cands⟩ b :=
  ⟨by have := l.made; simp only [List.length_append]; omega,
    fun hm => (hH b hm).elim l.plain fun he => by have := l.made; omega,
    fun y ⟨d, hd, hm⟩ => by
      rw [cell?_new] at hd
      split at hd
      · cases hd; exact hw hm
      · exact l.free y ⟨d, hd, hm⟩⟩

theorem Loose.not_new (l : Loose m b) : Word.ref m.heap.length ≠ .ref b := fun he => by
  injection he with he; have := l.made; omega

/-- A new node is another object. -/
theorem Mem.node_loose (l : Loose m b) (hw : .ref b ∉ ws) :
    Loose (m.node ws).1 b ∧ (m.node ws).2 ≠ .ref b :=
  ⟨push_loose l hw fun _ => .inl, l.not_new⟩

theorem Mem.share_loose (l : Loose m b) (hw : w ≠ .ref b) :
    Loose (m.share w).1 b ∧ (m.share w).2 ≠ .ref b :=
  ⟨push_loose l (by simpa using fun he => hw he.symm) fun a ha => by simpa using ha, l.not_new⟩

/-- What a handle holds is in another object. -/
theorem Mem.swap_loose (h : m.swap x w = .ok (m', r)) (l : Loose m b) (hw : w ≠ .ref b) :
    Loose m' b ∧ r ≠ .ref b := by
  cases x with
  | num n => cases h
  | ref a =>
    simp only [Mem.swap] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · cases h
        refine ⟨⟨by simpa using l.made, l.plain, fun y ⟨d, hd, hm⟩ => ?_⟩, fun he => ?_⟩
        · by_cases hy : y = a
          · subst hy
            rw [Heap.cell?_write_same hc] at hd; cases hd
            exact hw (List.mem_singleton.1 hm).symm
          · rw [Heap.cell?_write_ne hy] at hd; exact l.free y ⟨d, hd, hm⟩
        · cases hi : c.items with
          | nil => rw [hi] at he; cases he
          | cons i is => rw [hi] at he; exact l.free a ⟨c, hc, by rw [hi, ← he]; simp⟩
      · cases h

/-- A write in place holds nothing new but what it is given. -/
theorem Mem.edit_loose {f : List Word → List Word × List Word} (h : m.edit x f = .ok m')
    (l : Loose m b) (hf : ∀ is, .ref b ∉ is → .ref b ∉ (f is).1) : Loose m' b := by
  cases x with
  | num n => cases h
  | ref a =>
    simp only [Mem.edit] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · refine Mem.drop_loose h ⟨by simpa using l.made, l.plain, fun y ⟨d, hd, hm⟩ => ?_⟩
        by_cases hy : y = a
        · subst hy
          simp only at hd
          rw [Heap.cell?_write_same hc] at hd; cases hd
          exact hf _ (fun hm => l.free y ⟨c, hc, hm⟩) hm
        · simp only at hd
          rw [Heap.cell?_write_ne hy] at hd; exact l.free y ⟨d, hd, hm⟩
      · cases h

/-- The test of a write gives the object it was given, or another. -/
theorem Mem.own_loose (h : m.own x = .ok (m', r)) (l : Loose m b) :
    Loose m' b ∧ (r = .ref b → x = .ref b) := by
  cases x with
  | num n => cases h
  | ref a =>
    simp only [Mem.own] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · cases h
      · split at h
        · cases h; exact ⟨l, id⟩
        · split at h
          · cases h
          · rename_i m₁ h₁
            split at h
            · cases h
            · rename_i m₂ h₂
              cases h
              have l₁ := Mem.dupAll_loose _ h₁ l
              have l₂ := Mem.node_loose l₁ (ws := c.items) fun hm => l.free a ⟨c, hc, hm⟩
              exact ⟨Mem.drop_loose h₂ l₂.1, fun he => absurd he l₂.2⟩

theorem Mem.rebuild_loose (h : m.rebuild x ws = .ok (m', r)) (l : Loose m b)
    (hw : .ref b ∉ ws) : Loose m' b ∧ (r = .ref b → x = .ref b) := by
  have l₁ := Mem.node_loose l hw
  have other : ∀ {q : Mem × Word}, (match (m.node ws).1.drop [x] with
      | .ok m' => Except.ok (m', (m.node ws).2)
      | .error e => .error e) = .ok q → Loose q.1 b ∧ (q.2 = .ref b → x = .ref b) := by
    intro q h
    split at h
    · rename_i m₂ h₂
      cases h
      exact ⟨Mem.drop_loose h₂ l₁.1, fun he => absurd he l₁.2⟩
    · cases h
  cases x with
  | num n => exact other h
  | ref a =>
    simp only [Mem.rebuild] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · split at h
        · rename_i m₂ h₂
          cases h
          exact ⟨Mem.edit_loose h₂ l fun _ _ => hw, id⟩
        · cases h
      · exact other h

/-- What an object holds is another object. -/
theorem Mem.items_loose (h : m.items x = .ok ws) (l : Loose m b) : .ref b ∉ ws := by
  cases x with
  | num n => cases h
  | ref a =>
    simp only [Mem.items] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · cases h
      · cases h; exact fun hm => l.free a ⟨c, hc, hm⟩

theorem Sound.collect_loose (s : Sound m σ ps) (l : Loose m b) : Loose m.collect b :=
  l.shrinks rfl (Nat.le_of_eq (by simp [Mem.collect, collected, without]))
    (s.right.collected m.cands).2

end Counts

end Stilt
