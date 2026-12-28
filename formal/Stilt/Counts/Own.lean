import Stilt.Counts.Alone
import Stilt.Counts.Steps

/-!
# What each operation leaves alone, and gives alone

Two facts of each operation of the counted heap. An object that nothing holds but one register is
still held by nothing else after an operation on others (`Loose`), and the object that a write, a
new node or `own` gives is one that nothing else holds (`Fresh`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put slot?)

theorem bind_ok {A B : Type} {x : Except Stop A} {f : A → Except Stop B} {b : B} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

/-- What agrees with a result that is there. -/
theorem Same.ok {A B : Type} {R : A → B → Prop} {x : Except Stop A} {y : Except Stop B} {a : A}
    (h : Same R x y) (hx : x = .ok a) : ∃ b, y = .ok b ∧ R a b := by
  subst hx
  match y, h with
  | .ok b, h => exact ⟨b, rfl, h⟩

variable {m m' : Mem} {σ : List Val} {ps as : List Pair} {x w r : Word} {u v : Val} {b : Nat}
  {i : Int64}

/-! ## What stays loose -/

theorem copy_loose (h : counted.copy m w = .ok (m', r)) (l : Loose m b) :
    Loose m' b ∧ r = w := by
  obtain ⟨m₁, h₁, h₂⟩ := bind_ok.1 h
  cases h₂; exact ⟨Mem.dup_loose h₁ l, rfl⟩

theorem part_loose (h : counted.part m x i = .ok (m', r)) (l : Loose m b) :
    Loose m' b ∧ r ≠ .ref b := by
  obtain ⟨ws, h₁, h₂⟩ := bind_ok.1 h
  cases hk : slot? i ws.length with
  | none => rw [hk] at h₂; cases h₂
  | some k =>
    rw [hk] at h₂
    obtain ⟨m₁, h₃, h₄⟩ := bind_ok.1 h₂
    cases h₄
    refine ⟨Mem.dup_loose h₃ l, fun he => Mem.items_loose h₁ l ?_⟩
    have hlt := Builds.slot?_lt hk
    rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt

theorem set_loose (h : counted.set m x i w = .ok (m', r)) (l : Loose m b) (hw : w ≠ .ref b) :
    Loose m' b ∧ (r = .ref b → x = .ref b) := by
  obtain ⟨ws, _, h₂⟩ := bind_ok.1 h
  cases hk : slot? i ws.length with
  | none => rw [hk] at h₂; cases h₂
  | some k =>
    rw [hk] at h₂
    obtain ⟨⟨m₁, x₁⟩, h₃, h₄⟩ := bind_ok.1 h₂
    obtain ⟨m₂, h₅, h₆⟩ := bind_ok.1 h₄
    cases h₆
    obtain ⟨l₁, hx⟩ := Mem.own_loose h₃ l
    exact ⟨Mem.edit_loose h₅ l₁ fun is hi hm =>
      (List.mem_or_eq_of_mem_set hm).elim hi fun he => hw he.symm, hx⟩

theorem push_loose' (h : counted.push m x w = .ok (m', r)) (l : Loose m b) (hw : w ≠ .ref b) :
    Loose m' b ∧ (r = .ref b → x = .ref b) := by
  obtain ⟨⟨m₁, x₁⟩, h₃, h₄⟩ := bind_ok.1 h
  obtain ⟨m₂, h₅, h₆⟩ := bind_ok.1 h₄
  cases h₆
  obtain ⟨l₁, hx⟩ := Mem.own_loose h₃ l
  exact ⟨Mem.edit_loose h₅ l₁ fun is hi hm => (List.mem_append.1 hm).elim hi fun he =>
    hw (List.mem_singleton.1 he).symm, hx⟩

/-! ## What is given alone -/

theorem node_fresh (s : Sound m σ (as ++ ps)) :
    Fresh (m.node (words as)).1 (words ps) (m.node (words as)).2 :=
  s.node.fresh (c := ⟨1, words as⟩) (by
    show Heap.cell? (m.heap ++ [some ⟨1, words as⟩]) _ = _
    rw [cell?_new, ite_eq_left rfl]) rfl fun hm => by
      have := s.made _ hm; omega

theorem own_fresh (s : Sound m σ ((x, v) :: ps)) (h : counted.own m x = .ok (m', r)) :
    Fresh m' (words ps) r ∧ ∃ v', Sound m' σ ((r, v') :: ps) := by
  rcases stands_cases (s.stands (x, v) (by simp)) with ⟨vs, a, c, rfl, rfl, _⟩ | ⟨_, h₂, _⟩
  · obtain ⟨m₁, b, h₁, _, s₁, d, hd, h1⟩ := s.own
    have h' : m.own (.ref a) = .ok (m', r) := h
    rw [h₁] at h'
    cases h'
    have hb : b ∉ m'.handles := by
      cases s₁.stands _ List.mem_cons_self with | node ha => exact ha
    exact ⟨s₁.fresh hd h1 hb, _, s₁⟩
  · have h' : m.own x = .ok (m', r) := h
    rw [h₂] at h'; cases h'

/-- A write in place leaves what nothing else holds so. -/
theorem edit_fresh {f : List Word → List Word × List Word} {ws : List Word}
    (hf : Fresh m ws x) (h : m.edit x f = .ok m')
    (hn : ∀ b is, x = .ref b → .ref b ∉ is → .ref b ∉ (f is).1) : Fresh m' ws x := by
  obtain ⟨b, rfl, l, hw⟩ := hf
  exact ⟨b, rfl, Mem.edit_loose h l fun is => hn b is rfl, hw⟩

theorem Fresh.less {ws ws' : List Word} (h : Fresh m ws x) (hs : ∀ y ∈ ws', y ∈ ws) :
    Fresh m ws' x := h.imp fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun hm => h₃ (hs _ hm)⟩

theorem set_fresh (s : Sound m σ ((w, u) :: (x, v) :: ps))
    (h : counted.set m x i w = .ok (m', r)) : Fresh m' (words ps) r := by
  obtain ⟨ws, _, h₂⟩ := bind_ok.1 h
  cases hk : slot? i ws.length with
  | none => rw [hk] at h₂; cases h₂
  | some k =>
    rw [hk] at h₂
    obtain ⟨⟨m₁, x₁⟩, h₃, h₄⟩ := bind_ok.1 h₂
    obtain ⟨m₂, h₅, h₆⟩ := bind_ok.1 h₄
    cases h₆
    have hf := (own_fresh (s.perm (List.Perm.swap _ _ _)) h₃).1
    refine (edit_fresh hf h₅ fun b is hx hi hm => ?_).less fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨b', hb', _, hn⟩ := hf
    rcases List.mem_or_eq_of_mem_set hm with hm | he
    · exact hi hm
    · rw [hx] at hb'; injection hb' with hb'; subst hb'
      exact hn (by rw [he]; exact List.mem_cons_self)

theorem push_fresh (s : Sound m σ ((w, u) :: (x, v) :: ps))
    (h : counted.push m x w = .ok (m', r)) : Fresh m' (words ps) r := by
  obtain ⟨⟨m₁, x₁⟩, h₃, h₄⟩ := bind_ok.1 h
  obtain ⟨m₂, h₅, h₆⟩ := bind_ok.1 h₄
  cases h₆
  have hf := (own_fresh (s.perm (List.Perm.swap _ _ _)) h₃).1
  refine (edit_fresh hf h₅ fun b is hx hi hm => ?_).less fun y hy => List.mem_cons_of_mem _ hy
  obtain ⟨b', hb', _, hn⟩ := hf
  rcases List.mem_append.1 hm with hm | hm
  · exact hi hm
  · rw [hx] at hb'; injection hb' with hb'; subst hb'
    exact hn (by rw [List.mem_singleton.1 hm]; exact List.mem_cons_self)

theorem rebuild_fresh (s : Sound m σ ((x, v) :: (as ++ ps)))
    (h : counted.rebuild m x (words as) = .ok (m', r)) : Fresh m' (words ps) r := by
  have hnode := node_fresh (s.perm (qs := as ++ (x, v) :: ps) List.perm_middle.symm)
  have other : ∀ {q : Mem × Word}, (match (m.node (words as)).1.drop [x] with
      | .ok m' => Except.ok (m', (m.node (words as)).2)
      | .error e => .error e) = .ok q → Fresh q.1 (words ps) q.2 := by
    intro q h
    split at h
    · rename_i m₂ h₂
      cases h
      obtain ⟨b, hb, l, hn⟩ := hnode
      exact ⟨b, hb, Mem.drop_loose h₂ l, fun hm => hn (List.mem_cons_of_mem _ hm)⟩
    · cases h
  have h' : m.rebuild x (words as) = .ok (m', r) := h
  cases x with
  | num n => exact other h'
  | ref a =>
    simp only [Mem.rebuild] at h'
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h'
    | some c =>
      simp only [hc] at h'
      split at h'
      · rename_i h1
        split at h'
        · rename_i m₂ h₂
          cases h'
          have hf := s.fresh hc h1.1 h1.2
          refine (edit_fresh hf h₂ fun b is hx _ hm => ?_).less fun y hy => by
            simp only [words, List.map_append, List.mem_append]; exact .inr hy
          obtain ⟨b', hb', _, hn⟩ := hf
          rw [hx] at hb'; injection hb' with hb'; subst hb'
          exact hn (by simp only [words, List.map_append, List.mem_append]; exact .inl hm)
        · cases h'
      · exact other h'

end Counts

end Stilt
