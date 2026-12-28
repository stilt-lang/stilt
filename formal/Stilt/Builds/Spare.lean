import Stilt.Builds.Refill

/-!
# The memory of the last list

A release build copies a list that something else holds into the memory of a list that an
assignment replaced, the function's *spare*, rather than ask for new memory
(`docs/design/release-optimizations.md`). `keep`, `copyList` and `freeSpare` are the three
functions of `compiler/stilt-codegen-c/src/spares.h`, with their tests in the same order.

The heap counts references as `Counts.lean` says. Two facts about a list are its address's alone:
`shared`, whether threads share it, so that only the runtime may count it, and `room`, for how many
elements its memory has room. The lists hold numbers: the compiler keeps no other.

Each function keeps the counts right and changes no other word that code holds. The examples at the
end show what each test decides. Two of them do without it: a copy over a list that something else
holds changes that one, and a second list kept beside the first leaves a count that is wrong.
-/

namespace Stilt

namespace Builds

/-- A value whose elements are numbers. -/
def Val.Flat (v : Val) : Prop := ∀ u ∈ v.items, ∃ n, u = .num n

/-- The references that a function's spare holds. -/
def spareRefs (spare : Option Nat) : List Word := spare.toList.map .ref

/-- `lt_free_spare`. -/
def freeSpare (h : Heap) (spare : Option Nat) : Heap := release h (spareRefs spare)

/-- `lt_keep_list(&spare, w)`: the heap and the spare once an assignment gives up `w`. -/
def keep (shared : Nat → Bool) (h : Heap) (spare : Option Nat) : Word → Heap × Option Nat
  | .num _ => (h, spare)
  | .ref a =>
    if shared a = false ∧ (h.cell? a).map (·.rc) = some 1 then (freeSpare h spare, some a)
    else (release h [.ref a], spare)

/-- `lt_copy_list(slot, &spare)` for a slot that holds the list at `o`: the heap and what the slot
then holds. The spare is empty from then on. -/
def copyList (shared : Nat → Bool) (room : Nat → Nat) (h : Heap) (spare : Option Nat)
    (o : Nat) : Heap × Word :=
  match spare, h.cell? o with
  | some s, some c =>
    if shared o = true ∨ room s < c.items.length then own (freeSpare h spare) (.ref o)
    else
      let copied := h.write s (some ⟨1, c.items⟩)
      (copied.write o (some { c with rc := c.rc - 1 }), .ref s)
  | _, _ => own (freeSpare h spare) (.ref o)

/-- What a function that keeps a spare holds for it: one reference to a list of numbers, which is
the only one, and which threads don't share. -/
inductive Spared (shared : Nat → Bool) (h : Heap) : Option Nat → List Pair → Prop
  | none : Spared shared h none []
  | some {s : Nat} {v : Val} : shared s = false → Sole h (.ref s) [] → v.Flat →
      Spared shared h (some s) [(.ref s, v)]

variable {shared : Nat → Bool} {room : Nat → Nat} {h h' : Heap} {ps ks : List Pair}
  {spare : Option Nat}

theorem Spared.refs (k : Spared shared h spare ks) : spareRefs spare = ks.map (·.1) := by
  cases k <;> rfl

/-- What changes nothing for the spare's list leaves it the function's alone. -/
theorem Spared.keeps (k : Spared shared h spare ks) (hk : Keeps h h' ks) :
    Spared shared h' spare ks := by
  cases k with
  | none => exact .none
  | some h1 h2 h3 => exact .some h1 ((hk _ List.mem_cons_self).2 _ h2) h3

/-- **The spare is released once**: what it holds goes, and nothing else changes. -/
theorem Spared.free (k : Spared shared h spare ks) (g : Good h (ks ++ ps)) :
    Good (freeSpare h spare) ps ∧ Keeps h (freeSpare h spare) ps := by
  unfold freeSpare; rw [k.refs]; exact g.release

/-- **Keeping a list is releasing it**, for all that code holds: the counts are right without the
reference that the assignment gave up, and every other word stands for what it did. The function
then keeps a list that is its own. -/
theorem Good.keep {w : Word} {v : Val} (g : Good h ((w, v) :: (ks ++ ps)))
    (k : Spared shared h spare ks) (hv : v.Flat) :
    ∃ ks', Spared shared (Builds.keep shared h spare w).1 (Builds.keep shared h spare w).2 ks' ∧
      Good (Builds.keep shared h spare w).1 (ks' ++ ps) ∧
      Keeps h (Builds.keep shared h spare w).1 ps := by
  cases w with
  | num n =>
    cases (g.reads _ List.mem_cons_self).ofNum
    exact ⟨ks, k, g.dropNum, .refl h ps⟩
  | ref a =>
    dsimp only [Builds.keep]
    split
    · rename_i hu
      obtain ⟨g', hk⟩ := k.free (g.perm (qs := ks ++ (.ref a, v) :: ps) List.perm_middle.symm)
      have alone : Sole h (.ref a) [] := by
        obtain ⟨c, hc, h1⟩ := Option.map_eq_some_iff.1 hu.2
        exact ⟨c, hc, h1⟩
      exact ⟨[(.ref a, v)], .some hu.1 ((hk _ List.mem_cons_self).2 _ alone) hv, g',
        hk.sub fun p hm => List.mem_cons_of_mem _ hm⟩
    · obtain ⟨g', hk⟩ := Good.release (rs := [(.ref a, v)]) g
      exact ⟨ks, k.keeps (hk.sub fun p hm => List.mem_append_left _ hm), g',
        hk.sub fun p hm => List.mem_append_right _ hm⟩

/-- Numbers are held by nothing. -/
theorem Good.addNums {rs : List Pair} (hr : ∀ p ∈ rs, ∃ n, p = (.num n, .num n))
    (g : Good h ps) : Good h (rs ++ ps) := by
  induction rs with
  | nil => exact g
  | cons p rs ih =>
    obtain ⟨n, rfl⟩ := hr p List.mem_cons_self
    exact (ih fun q hq => hr q (List.mem_cons_of_mem _ hq)).addNum n

theorem release_nums {ws : List Word} (hw : ∀ w ∈ ws, ∃ n, w = .num n) (h : Heap) :
    release h ws = h := by
  induction ws with
  | nil => exact release_nil h
  | cons w ws ih =>
    obtain ⟨n, rfl⟩ := hw w List.mem_cons_self
    rw [release_num]; exact ih fun x hx => hw x (List.mem_cons_of_mem _ hx)

/-- The elements of a list of numbers, as words. -/
theorem Reads.nums {a : Nat} {c : Cell} {v : Val} (hr : Reads h (.ref a) v) (hv : v.Flat)
    (hc : h.cell? a = some c) : ∃ vs, v = .list vs ∧ c.items.length = vs.length ∧
      (∀ w ∈ c.items, ∃ n, w = .num n) ∧
      ∀ p ∈ c.items.zip vs, ∃ n, p = (Word.num n, Val.num n) := by
  obtain ⟨c', vs, hc', rfl, hlen, hall⟩ := hr.items
  rw [hc] at hc'; cases hc'
  have hz : ∀ p ∈ c.items.zip vs, ∃ n, p = (Word.num n, Val.num n) := by
    intro p hp
    have hread := zip_reads hlen hall p hp
    obtain ⟨n, hn⟩ := hv p.2 (List.of_mem_zip hp).2
    obtain ⟨w, u⟩ := p
    cases hn; cases hread; exact ⟨n, rfl⟩
  refine ⟨vs, rfl, hlen, fun w hw => ?_, hz⟩
  have : w ∈ (c.items.zip vs).map (·.1) := by rw [zip_fst hlen]; exact hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
  obtain ⟨n, rfl⟩ := hz p hp
  exact ⟨n, rfl⟩

theorem Heap.write_self {a : Nat} {c : Cell} (hc : h.cell? a = some c) :
    h.write a (some c) = h := by
  have := Heap.cell?_eq_some.1 hc
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 this
  rw [← he]; exact List.set_getElem_self hl

/-- **A copy into the spare is the copy that the runtime makes**: the slot holds the same elements
in a list that nothing else holds, the counts are right without the slot's reference to the list
that it held, and every other word stands for what it did and reaches alone what it did.

`hn` is where the compiler puts the copy: at a write that found the list held by something else. -/
theorem Good.copyList {o : Nat} {v : Val} (g : Good h ((.ref o, v) :: (ks ++ ps)))
    (k : Spared shared h spare ks) (hv : v.Flat) (hn : ¬ Sole h (.ref o) []) :
    ∃ a, (Builds.copyList shared room h spare o).2 = .ref a ∧
      Good (Builds.copyList shared room h spare o).1 ((.ref a, .list v.items) :: ps) ∧
      Keeps h (Builds.copyList shared room h spare o).1 ps ∧
      Sole (Builds.copyList shared room h spare o).1 (.ref a) [] := by
  have runtime : ∃ a, (Builds.own (freeSpare h spare) (.ref o)).2 = .ref a ∧
      Good (Builds.own (freeSpare h spare) (.ref o)).1 ((.ref a, .list v.items) :: ps) ∧
      Keeps h (Builds.own (freeSpare h spare) (.ref o)).1 ps ∧
      Sole (Builds.own (freeSpare h spare) (.ref o)).1 (.ref a) [] := by
    obtain ⟨g', hk⟩ := k.free (g.perm (qs := ks ++ (.ref o, v) :: ps) List.perm_middle.symm)
    obtain ⟨a, h1, h2, h3, h4, _⟩ := g'.own
    exact ⟨a, h1, h2, (hk.sub fun p hm => List.mem_cons_of_mem _ hm).trans h3, h4⟩
  unfold Builds.copyList
  split
  · rename_i s c hc
    split
    · exact runtime
    cases k with
    | some hs alone hu =>
      rename_i u
      obtain ⟨d, hd, hd1⟩ := alone
      have hso : s ≠ o := fun he => hn (he ▸ ⟨d, hd, hd1⟩)
      obtain ⟨vs, rfl, hlen, _, hz⟩ := (g.reads _ List.mem_cons_self).nums hv hc
      obtain ⟨us, rfl, _, hds, _⟩ := (g.reads (.ref s, u) (by simp)).nums hu hd
      -- The elements of the source in the spare's memory.
      have g₁ : Good h ((.ref s, .list us) :: (c.items.zip vs ++ (.ref o, .list vs) :: ps)) :=
        (Good.addNums hz (g.perm (qs := (.ref s, .list us) :: (.ref o, .list vs) :: ps)
          (List.Perm.swap _ _ _))).perm List.perm_middle
      obtain ⟨g₂, hk₂, hs₂⟩ := g₁.fill hd hd1 hlen (.refl _)
      have hcell : ({ d with items := c.items } : Cell) = ⟨1, c.items⟩ := by rw [← hd1]
      rw [release_nums hds, hcell] at g₂ hk₂ hs₂
      -- One reference less to the source.
      obtain ⟨ws, _, g₃, hk₃⟩ := (g₂.perm (List.Perm.swap _ _ _)).letGo
      have hc' : (h.write s (some ⟨1, c.items⟩)).cell? o = some c :=
        (Heap.cell?_write_ne (Ne.symm hso) _).trans hc
      have h1 : c.rc ≠ 1 := fun h1 => hn ⟨c, hc, h1⟩
      have he : Builds.letGo (h.write s (some ⟨1, c.items⟩)) (.ref o) =
          ((h.write s (some ⟨1, c.items⟩)).write o (some { c with rc := c.rc - 1 }), []) := by
        simp only [Builds.letGo, hc']
        by_cases h0 : c.rc = 0
        · rw [ite_eq_left h0, show ({ c with rc := c.rc - 1 } : Cell) = c by
            obtain ⟨rc, items⟩ := c; cases h0; rfl, Heap.write_self hc']
        · rw [ite_eq_right h0, ite_eq_right h1]
      rw [he] at g₃ hk₃
      refine ⟨s, rfl, g₃, (hk₂.sub fun p hm => List.mem_cons_of_mem _ hm).trans
        (hk₃.sub fun p hm => List.mem_cons_of_mem _ hm), (hk₃ _ List.mem_cons_self).2 [] hs₂⟩
  · exact runtime

/-! ## Each test is needed

Each example leaves one test out, and gives a heap on which that shows. Address 0 holds `[1]`, and
address 1 holds `[2]`, or `[2, 3]` where the length matters. -/

section Needed

/-- What an operation is applied to: the counts and the elements of the two lists. -/
def two (rc rc' : Nat) (items : List Int64) : Heap :=
  [some ⟨rc, [.num 1]⟩, some ⟨rc', items.map .num⟩]

def own? : Nat → Bool := fun _ => false
def small : Nat → Nat := fun _ => 1

-- A list that something else holds isn't kept: a copy over it would change what that holds.
example : keep own? (two 2 2 [2]) none (.ref 0) = (two 1 2 [2], none) := by decide
example : (copyList own? small (two 2 2 [2]) (some 0) 1).1.cell? 0 = some ⟨1, [.num 2]⟩ := by
  decide

-- One that is the last reference is, and the copy is in its memory: no list is new.
example : keep own? (two 1 2 [2]) none (.ref 0) = (two 1 2 [2], some 0) := by decide
example : copyList own? small (two 1 2 [2]) (some 0) 1 =
    ([some ⟨1, [.num 2]⟩, some ⟨1, [.num 2]⟩], .ref 0) := by decide

-- A copy longer than the room isn't made there: the spare is released, and the copy is new.
example : copyList own? small (two 1 2 [2, 3]) (some 0) 1 =
    ([none, some ⟨1, [.num 2, .num 3]⟩, some ⟨1, [.num 2, .num 3]⟩], .ref 2) := by decide

-- A constant keeps its count of 0.
example : (copyList own? small (two 1 0 [2]) (some 0) 1).1.cell? 1 = some ⟨0, [.num 2]⟩ := by
  decide

-- The count of a list that threads share is left to the runtime, which is `own` here.
example : copyList (· == 1) small (two 1 2 [2]) (some 0) 1 =
    own (freeSpare (two 1 2 [2]) (some 0)) (.ref 1) := by decide

-- A second list to keep releases the first. Without that, address 0 keeps a count of 1 that no
-- reference has, so the counts aren't right for any words that code holds.
example : keep own? (two 1 1 [2]) (some 0) (.ref 1) = ([none, some ⟨1, [.num 2]⟩], some 1) := by
  decide
example {v : Val} : ¬ Good (two 1 1 [2]) [(.ref 1, v)] := by
  intro g
  have := g.counts 0 ⟨1, [.num 1]⟩ rfl
  simp [roots, Heap.refs, two, countIn] at this

end Needed

end Builds

end Stilt
