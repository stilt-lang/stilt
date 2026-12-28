import Stilt.Counts.Pointers

/-!
# What a build knows is right

The two facts that hold at each step of code that keeps headers (`Right`): a pointer leads only
where its register's origin says, and each header that the build knows is that of the list that is
there now. A write through a pointer keeps them once the places that the origin has are forgotten
(`Right.wrote`).
-/

namespace Stilt

namespace Counts

namespace Headers

variable {B : Build} {m m' : Mem} {h h' : Vars} {k k' : Known} {first : Values}

@[simp] theorem put_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    put f k v k = v := by simp [put]

theorem put_ne {α β : Type} [DecidableEq α] (f : α → β) {j k : α} (v : β) (hj : j ≠ k) :
    put f k v j = f j := by simp [put, hj]

/-! ## Origins -/

theorem Origin.le_has {o o' : Origin} (hle : o.le first o' = true) {l : Loc}
    (hl : o.has first l = true) : o'.has first l = true := by
  cases o' with
  | unknown => cases l <;> rfl
  | _ =>
    cases o with
    | place p => rw [show l = .place p by simpa [Origin.has] using hl]; exact hle
    | _ => simp only [Origin.le, beq_iff_eq] at hle; first | cases hle; exact hl | cases hle

theorem Build.past_has {o : Origin} {l l' : Loc} {n : Nat} (hl : o.has B.first l = true)
    (h : B.past l n = some l') : (o.past B.first n).has B.first l' = true ∧
      (o.any B.first).has B.first l' = true := by
  cases l with
  | elem a i =>
    cases h
    cases o <;> simp_all [Origin.has, Origin.past, Origin.any]
  | place q =>
    simp only [Build.past] at h
    split at h
    · rename_i hv
      cases h
      cases o <;> simp_all [Origin.has, Origin.past, Origin.any]
    · cases h

theorem Origin.place?_has {o : Origin} {p : Nat} {l : Loc} (hp : o.place? = some p)
    (hl : o.has first l = true) : l = .place p := by
  cases o <;> simp_all [Origin.place?, Origin.has]

/-! ## What is true at each step -/

/-- A word that memory may hold: no pointer, and no list that isn't made yet. -/
def Plain (m : Mem) : Datum → Prop
  | .num _ => True
  | .list a => a < m.lists.length
  | .ptr _ => False

/-- What a word may hold stays so while no list goes. -/
theorem Plain.mono (hl : m.lists.length ≤ m'.lists.length) : ∀ {v}, Plain m v → Plain m' v
  | .num _, _ => trivial
  | .list _, h => Nat.lt_of_lt_of_le h hl

/-- The memory is as the build takes it to be. -/
structure Right (B : Build) (k : Known) (m : Mem) (h : Vars) : Prop where
  /-- A pointer leads where its register's origin says. -/
  leads : ∀ x l, m.regs x = .ptr l → (B.org x).has B.first l = true
  regs : ∀ y a, m.regs y = .list a → a < m.lists.length
  places : ∀ p, Plain m (m.places p)
  items : ∀ (a : Nat) xs, m.lists[a]? = some xs → ∀ v ∈ xs, Plain m v
  /-- The variables hold the header of the list that is there now. -/
  place : ∀ p, Key.place p ∈ k.held → m.header (m.places p) = some (h (.place p))
  reg : ∀ y, Key.reg y ∈ k.held → m.header (m.regs y) = some (h (.reg y))
  copies : ∀ y p, (y, p) ∈ k.copies → m.regs y = m.places p

/-- A build may know less. -/
theorem Right.less (r : Right B k m h) (hh : k'.held ⊆ k.held) (hc : k'.copies ⊆ k.copies) :
    Right B k' m h :=
  { r with place := fun p hp => r.place p (hh hp), reg := fun y hy => r.reg y (hh hy),
           copies := fun y p hm => r.copies y p (hc hm) }

theorem Right.start (hr : ∀ x, Plain m (m.regs x)) (hp : ∀ p, Plain m (m.places p))
    (hi : ∀ (a : Nat) xs, m.lists[a]? = some xs → ∀ v ∈ xs, Plain m v) : Right B {} m h where
  leads x l hx := by have := hr x; rw [hx] at this; exact this.elim
  regs y a hy := by have := hr y; rw [hy] at this; exact this
  places := hp
  items := hi
  place p hm := by cases hm
  reg y hm := by cases hm
  copies y p hm := by cases hm

theorem Known.mem_forget {d : Nat} {key : Key} :
    key ∈ (k.forget d).held ↔ key ∈ k.held ∧ key ≠ .reg d := by simp [Known.forget]

/-- A register set: what it held is forgotten. -/
theorem Right.setReg (r : Right B k m h) (d : Nat) {v : Datum}
    (hv : ∀ l, v = .ptr l → (B.org d).has B.first l = true)
    (ha : ∀ a, v = .list a → a < m.lists.length) :
    Right B (k.forget d) (m.setReg d v) h where
  regs y a hy := by
    by_cases hd : y = d
    · subst hd; exact ha a (by simpa [Mem.setReg] using hy)
    · exact r.regs y a (by simpa [Mem.setReg, put_ne _ _ hd] using hy)
  leads x l hx := by
    by_cases hd : x = d
    · subst hd; exact hv l (by simpa [Mem.setReg] using hx)
    · exact r.leads x l (by simpa [Mem.setReg, put_ne _ _ hd] using hx)
  places := r.places
  items := r.items
  place p hm := r.place p (Known.mem_forget.1 hm).1
  reg y hm := by
    obtain ⟨hm, hne⟩ := Known.mem_forget.1 hm
    have hy : y ≠ d := fun he => hne (he ▸ rfl)
    have := r.reg y hm
    simpa [Mem.setReg, put_ne _ _ hy, Mem.header] using this
  copies y p hm := by
    simp only [Known.forget, List.mem_filter, decide_eq_true_eq] at hm
    simpa [Mem.setReg, put_ne _ _ hm.2] using r.copies y p hm.1

theorem mem_of_lookup {y p : Nat} : ∀ {xs : List (Nat × Nat)}, xs.lookup y = some p → (y, p) ∈ xs
  | (z, q) :: xs, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h; rw [beq_iff_eq.1 he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- What a register that was read from a place holds is the list of that place. -/
theorem Right.key (r : Right B k m h) (y : Nat) (hm : k.key y ∈ k.held) :
    m.header (m.regs y) = some (h (k.key y)) := by
  unfold Known.key at hm ⊢
  split at hm
  · rename_i p hp
    rw [r.copies y p (mem_of_lookup hp)]
    exact r.place p hm
  · rename_i hp
    exact r.reg y hm

/-- **The header that the variables hold is the one in memory.** -/
theorem Right.headerOf (r : Right B k m h) (y : Nat) :
    Build.headerOf k h m (k.key y) (m.regs y) = m.header (m.regs y) := by
  unfold Build.headerOf
  split
  · rename_i hm; exact (r.key y hm).symm
  · rfl

/-- The variables given a header that is the one in memory. -/
theorem Right.hold (r : Right B k m h) {key : Key} {hd : Nat × Nat}
    (hk : m.header (match key with | .place p => m.places p | .reg y => m.regs y) = some hd) :
    Right B (k.hold key) m (put h key hd) :=
  { r with
    place := fun p hm => by
      by_cases hp : Key.place p = key
      · subst hp; simpa using hk
      · rw [put_ne _ _ hp]; exact r.place p ((List.mem_cons.1 hm).resolve_left hp)
    reg := fun y hm => by
      by_cases hy : Key.reg y = key
      · subst hy; simpa using hk
      · rw [put_ne _ _ hy]; exact r.reg y ((List.mem_cons.1 hm).resolve_left hy) }

theorem Known.mem_forgetPlaces {p : Nat → Bool} {q : Nat} :
    Key.place q ∈ (k.forgetPlaces p).held ↔ Key.place q ∈ k.held ∧ p q = false := by
  simp [Known.forgetPlaces, Key.at]

theorem Known.reg_forgetPlaces {p : Nat → Bool} {y : Nat} :
    Key.reg y ∈ (k.forgetPlaces p).held ↔ Key.reg y ∈ k.held := by
  simp [Known.forgetPlaces, Key.at]

/-- **A write through a pointer**, whose origin's places are forgotten: the headers of every other
place and of every register are still right, when no list changed its length. -/
theorem Right.wrote (r : Right B k m h) {x : Nat} {l : Loc} (hx : m.regs x = .ptr l)
    (hregs : m'.regs = m.regs) (hp : ∀ q, l ≠ .place q → m'.places q = m.places q)
    (hv : ∀ q, Plain m' (m'.places q))
    (hi : ∀ (a : Nat) xs, m'.lists[a]? = some xs → ∀ v ∈ xs, Plain m' v)
    (hl : ∀ (a : Nat) xs, m.lists[a]? = some xs →
      ∃ ys, m'.lists[a]? = some ys ∧ ys.length = xs.length) :
    Right B (k.forgetPlaces fun q => (B.org x).has B.first (.place q)) m' h := by
  have hh : ∀ v hd, m.header v = some hd → m'.header v = some hd := by
    intro v hd hv
    cases v with
    | list a =>
      obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨ys, hys, he⟩ := hl a xs hxs
      simp [Mem.header, hys, he]
    | num n => cases hv
    | ptr l => cases hv
  have hq : ∀ q, (B.org x).has B.first (.place q) = false →
      m'.places q = m.places q := fun q hn => hp q fun he => by
    have := r.leads x l hx
    rw [he, hn] at this; cases this
  exact {
    leads := fun y l hy => r.leads y l (hregs ▸ hy)
    regs := fun y a hy => by
      have ha := r.regs y a (hregs ▸ hy)
      obtain ⟨ys, hys, _⟩ := hl a _ (List.getElem?_eq_getElem ha)
      exact (List.getElem?_eq_some_iff.1 hys).1
    places := hv
    items := hi
    place := fun q hm => by
      obtain ⟨hm, hn⟩ := Known.mem_forgetPlaces.1 hm
      rw [hq q hn]; exact hh _ _ (r.place q hm)
    reg := fun y hm => by
      rw [hregs]; exact hh _ _ (r.reg y (Known.reg_forgetPlaces.1 hm))
    copies := fun y q hm => by
      simp only [Known.forgetPlaces, List.mem_filter, Bool.not_eq_true'] at hm
      rw [hregs, hq q hm.2]; exact r.copies y q hm.1 }

end Headers

end Counts

end Stilt
