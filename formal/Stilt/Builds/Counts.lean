import Stilt.Builds.Heap

/-!
# Counts that are right

What ties a heap to the values it stands for. `Reads h w v` says that the word `w` stands for the
value `v` in the heap `h`: the lists it leads to are there, and hold what `v` holds. `Good h ps`
says that each pair of `ps`, a word that code holds and a value, is such a pair, and that each
list's count is the number of references to it: those that lists hold and those of `ps`.

A list whose count is 1 is then reached by one reference alone, so changing it or freeing it
changes what no other word stands for (`Good.elsewhere`): this is what a test of the count gives.
-/

namespace Stilt

namespace Builds

/-- The word `w` stands for the value `v`. -/
inductive Reads (h : Heap) : Word → Val → Prop
  | num (n : Int64) : Reads h (.num n) (.num n)
  | list {a : Nat} {c : Cell} {vs : List Val} (hc : h.cell? a = some c)
      (hlen : c.items.length = vs.length)
      (hall : ∀ i, i < vs.length → Reads h (c.items.getD i default) (vs.getD i default)) :
      Reads h (.ref a) (.list vs)

/-- A word stands for a value by the lists it leads to: a heap that holds the same elements at
each address where `h` holds a list gives the same value. -/
theorem Reads.mono {h h' : Heap} {w : Word} {v : Val} (hr : Reads h w v)
    (hh : ∀ a c, h.cell? a = some c → ∃ c', h'.cell? a = some c' ∧ c'.items = c.items) :
    Reads h' w v := by
  induction hr with
  | num n => exact .num n
  | list hc hlen _ ih =>
    obtain ⟨c', hc', hi⟩ := hh _ _ hc
    exact .list hc' (hi ▸ hlen) fun i hi' => by rw [hi]; exact ih i hi'

/-- A list that no list of the heap refers to, and that `w` isn't, is none of those that `w`
leads to, whatever becomes of it. -/
theorem Reads.elsewhere {h h' : Heap} {w : Word} {v : Val} {b : Nat} (hr : Reads h w v)
    (hw : w ≠ .ref b) (hb : h.refs b = 0) (hh : ∀ a, a ≠ b → h'.cell? a = h.cell? a) :
    Reads h' w v := by
  induction hr with
  | num n => exact .num n
  | @list a c vs hc hlen _ ih =>
    have ha : a ≠ b := fun he => hw (by rw [he])
    refine .list ((hh a ha).trans hc) hlen fun i hi => ih i hi fun he => ?_
    have hmem : Word.ref b ∈ c.items := by
      rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have := List.count_pos_iff.2 hmem
    have := Heap.count_le_refs hc b
    omega

/-- The elements of a list that a word names stand for the elements of its value. -/
theorem Reads.items {h : Heap} {a : Nat} {v : Val} (hr : Reads h (.ref a) v) :
    ∃ c vs, h.cell? a = some c ∧ v = .list vs ∧ c.items.length = vs.length ∧
      ∀ i, i < vs.length → Reads h (c.items.getD i default) (vs.getD i default) := by
  cases hr with
  | list hc hlen hall => exact ⟨_, _, hc, rfl, hlen, hall⟩

theorem Reads.ofNum {h : Heap} {n : Int64} {v : Val} (hr : Reads h (.num n) v) : v = .num n := by
  cases hr; rfl

/-- A word gives the number that its value gives. -/
theorem Reads.toNum_eq {h : Heap} {w : Word} {v : Val} (hr : Reads h w v) :
    w.toNum = v.toNum := by cases hr <;> rfl

/-- A word gives as many elements as its value, each of which stands for the value's. -/
theorem Reads.items_eq {h : Heap} {w : Word} {v : Val} (hr : Reads h w v) :
    (w.items h).length = v.items.length ∧
      ∀ i, i < v.items.length → Reads h ((w.items h).getD i default) (v.items.getD i default) := by
  cases hr with
  | num n => exact ⟨rfl, fun i hi => absurd hi (by simp [Val.items])⟩
  | list hc hlen hall =>
    simp only [Word.items, hc, Option.map_some, Option.getD_some, Val.items]
    exact ⟨hlen, hall⟩

/-- A word that code holds, and the value it stands for. -/
abbrev Pair := Word × Val

/-- How many of the words of `ps` refer to the list at `a`. -/
def roots (ps : List Pair) (a : Nat) : Nat := (ps.map (·.1)).count (.ref a)

@[simp] theorem roots_nil (a : Nat) : roots [] a = 0 := rfl

theorem roots_cons (p : Pair) (ps : List Pair) (a : Nat) :
    roots (p :: ps) a = roots ps a + if p.1 = .ref a then 1 else 0 := by
  simp [roots, List.count_cons]

theorem roots_append (ps qs : List Pair) (a : Nat) :
    roots (ps ++ qs) a = roots ps a + roots qs a := by simp [roots]

theorem roots_perm {ps qs : List Pair} (h : ps.Perm qs) (a : Nat) : roots ps a = roots qs a :=
  (h.map _).count_eq _

/-- The words that code holds stand for their values, each list's count, unless it is part of the
program, is the number of references to it, and no list refers to an address not made yet. -/
structure Good (h : Heap) (ps : List Pair) : Prop where
  reads : ∀ p ∈ ps, Reads h p.1 p.2
  counts : ∀ a c, h.cell? a = some c → c.rc = 0 ∨ c.rc = h.refs a + roots ps a
  made : ∀ a c, h.cell? a = some c → ∀ b, .ref b ∈ c.items → b < h.length

theorem Good.perm {h : Heap} {ps qs : List Pair} (g : Good h ps) (hp : ps.Perm qs) : Good h qs where
  reads p hm := g.reads p (hp.mem_iff.2 hm)
  counts a c hc := by rw [← roots_perm hp]; exact g.counts a c hc
  made := g.made

/-- A number is held by nothing, so one more or one less changes no count. -/
theorem Good.addNum {h : Heap} {ps : List Pair} (g : Good h ps) (n : Int64) :
    Good h ((.num n, .num n) :: ps) where
  reads p hm := by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .num n
    · exact g.reads p hm
  counts a c hc := by simpa [roots_cons] using g.counts a c hc
  made := g.made

theorem Good.dropNum {h : Heap} {ps : List Pair} {n : Int64} {v : Val}
    (g : Good h ((.num n, v) :: ps)) : Good h ps where
  reads p hm := g.reads p (List.mem_cons_of_mem _ hm)
  counts a c hc := by simpa [roots_cons] using g.counts a c hc
  made := g.made

/-- The list whose count is 1 and that code holds a reference to: no list refers to it, and code
holds no other reference to it. -/
theorem Good.sole {h : Heap} {ps : List Pair} {a : Nat} {v : Val} {c : Cell}
    (g : Good h ((.ref a, v) :: ps)) (hc : h.cell? a = some c) (h1 : c.rc = 1) :
    h.refs a = 0 ∧ ∀ p ∈ ps, p.1 ≠ .ref a := by
  have := g.counts a c hc
  simp only [roots_cons, ite_true] at this
  refine ⟨by omega, fun p hm he => ?_⟩
  have : 0 < roots ps a := List.count_pos_iff.2 (List.mem_map.2 ⟨p, hm, he⟩)
  omega

/-! ## Lists that only one reference reaches -/

/-- The list that `w` names, and each list on the way from it by the indexes `is`, are held by one
reference alone: their counts are 1. -/
def Sole (h : Heap) : Word → List Int64 → Prop
  | .num _, _ => False
  | .ref a, [] => ∃ c, h.cell? a = some c ∧ c.rc = 1
  | .ref a, i :: is => ∃ c k, h.cell? a = some c ∧ c.rc = 1 ∧ slot? i c.items.length = some k ∧
      Sole h (c.items.getD k default) is

theorem Sole.num {h : Heap} {n : Int64} {is : List Int64} (hs : Sole h (.num n) is) : False := by
  cases is <;> exact hs

/-- What is held alone along a path is held alone along each part of it from its start. -/
theorem Sole.prefix {h : Heap} {w : Word} {is js : List Int64} (hs : Sole h w (is ++ js)) :
    Sole h w is := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n => cases js <;> exact hs.elim
    | ref a =>
      cases js with
      | nil => exact hs
      | cons j js => obtain ⟨c, _, hc, h1, _⟩ := hs; exact ⟨c, hc, h1⟩
  | cons i is ih =>
    cases w with
    | num n => exact hs.elim
    | ref a =>
      obtain ⟨c, k, hc, h1, hk, hs⟩ := hs
      exact ⟨c, k, hc, h1, hk, ih hs⟩

/-- Lists that one reference reaches stay so when the list at `b` changes, and its count wasn't
1. -/
theorem Sole.of_ne_one {h h' : Heap} {w : Word} {is : List Int64} {b : Nat} (hs : Sole h w is)
    (hb : ∀ c, h.cell? b = some c → c.rc ≠ 1) (hh : ∀ a, a ≠ b → h'.cell? a = h.cell? a) :
    Sole h' w is := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n => exact hs
    | ref a =>
      obtain ⟨c, hc, h1⟩ := hs
      exact ⟨c, (hh a fun he => hb c (he ▸ hc) h1).trans hc, h1⟩
  | cons i is ih =>
    cases w with
    | num n => exact hs
    | ref a =>
      obtain ⟨c, k, hc, h1, hk, hs⟩ := hs
      exact ⟨c, k, (hh a fun he => hb c (he ▸ hc) h1).trans hc, h1, hk, ih hs⟩

/-- An element of a list that a position names is one of its elements. -/
theorem getD_mem {α : Type} {xs : List α} {k : Nat} {d : α} (h : k < xs.length) :
    xs.getD k d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- They stay so when the list at `b` changes, and no list refers to it but one whose count isn't
1. -/
theorem Sole.of_parent {h h' : Heap} {w : Word} {is : List Int64} {b : Nat} (hs : Sole h w is)
    (hw : w ≠ .ref b)
    (hb : ∀ a c, h.cell? a = some c → c.rc = 1 → Word.ref b ∉ c.items)
    (hh : ∀ a, a ≠ b → h'.cell? a = h.cell? a) : Sole h' w is := by
  induction is generalizing w with
  | nil =>
    cases w with
    | num n => exact hs
    | ref a =>
      obtain ⟨c, hc, h1⟩ := hs
      exact ⟨c, (hh a fun he => hw (he ▸ rfl)).trans hc, h1⟩
  | cons i is ih =>
    cases w with
    | num n => exact hs
    | ref a =>
      obtain ⟨c, k, hc, h1, hk, hs⟩ := hs
      exact ⟨c, k, (hh a fun he => hw (he ▸ rfl)).trans hc, h1, hk,
        ih hs fun he => hb a c hc h1 (he ▸ getD_mem (slot?_lt hk))⟩

/-- No list whose elements are counted refers to one that the heap's lists hold no reference
to. -/
theorem Heap.not_mem_of_refs {h : Heap} {b : Nat} (hb : h.refs b = 0) {a : Nat} {c : Cell}
    (hc : h.cell? a = some c) : Word.ref b ∉ c.items := fun hm => by
  have := List.count_pos_iff.2 hm
  have := Heap.count_le_refs hc b
  omega

/-- What a step of the heap keeps for the words of `ps`: what each stands for, and what each
reaches alone. -/
def Keeps (h h' : Heap) (ps : List Pair) : Prop :=
  ∀ p ∈ ps, (∀ v, Reads h p.1 v → Reads h' p.1 v) ∧ ∀ is, Sole h p.1 is → Sole h' p.1 is

theorem Keeps.refl (h : Heap) (ps : List Pair) : Keeps h h ps :=
  fun _ _ => ⟨fun _ => id, fun _ => id⟩

theorem Keeps.trans {h h₁ h₂ : Heap} {ps : List Pair} (k₁ : Keeps h h₁ ps) (k₂ : Keeps h₁ h₂ ps) :
    Keeps h h₂ ps := fun p hm =>
  ⟨fun v hr => (k₂ p hm).1 v ((k₁ p hm).1 v hr), fun is hs => (k₂ p hm).2 is ((k₁ p hm).2 is hs)⟩

theorem Keeps.sub {h h' : Heap} {ps qs : List Pair} (k : Keeps h h' ps) (hs : ∀ p ∈ qs, p ∈ ps) :
    Keeps h h' qs := fun p hm => k p (hs p hm)

/-- A list that code holds the one reference to may change or go, and every other word that code
holds stands for what it did and reaches alone what it did. -/
theorem Good.elsewhere {h h' : Heap} {ps : List Pair} {a : Nat} {v : Val} {c : Cell}
    (g : Good h ((.ref a, v) :: ps)) (hc : h.cell? a = some c) (h1 : c.rc = 1)
    (hh : ∀ b, b ≠ a → h'.cell? b = h.cell? b) : Keeps h h' ps := by
  obtain ⟨hr, hp⟩ := g.sole hc h1
  exact fun p hm => ⟨fun v hv => hv.elsewhere (hp p hm) hr hh,
    fun is hs => hs.of_parent (hp p hm) (fun _ _ hc' _ => Heap.not_mem_of_refs hr hc') hh⟩

end Builds

end Stilt
