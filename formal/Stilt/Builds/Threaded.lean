import Stilt.Builds.Release

/-!
# Freeing a value of any depth without a stack

A release build frees a list, or a value of a recursive type, and what only it holds, in a loop. An
object whose last reference went waits, and what it held of its first word links it to the next
that waits. So the loop holds two addresses, however deep the value is (builds.same-meaning: no
stack overflows where a debug build's doesn't). The objects are lists here, as on the rest of this
heap.

The loop faults if it reads the count of an object that waits or is freed, or frees one that
doesn't wait. `threaded_release`: when the counts are right it does neither, it ends within a turn
for each object of the heap, and it leaves the heap that `release` does.
-/

namespace Stilt

namespace Builds

/-- A block of memory: a list, one whose last reference went, whose first word is a link, or one
given back. -/
inductive Block where
  | live (c : Cell)
  | dead (next : Option Nat) (items : List Word)
  | free
deriving DecidableEq, Repr

abbrev Memory := List Block

/-- The list that a block is to code. -/
def Block.cell? : Block → Option Cell
  | .live c => some c
  | _ => none

/-- What memory is to code: neither a block that waits nor one given back is a list. -/
def Memory.heap (m : Memory) : Heap := m.map Block.cell?

/-- A heap in memory. -/
def Heap.memory (h : Heap) : Memory := h.map fun
  | some c => .live c
  | none => .free

/-- One reference less to a word. A list whose last it was waits, linked to those that did. -/
def unhold (m : Memory) (next : Option Nat) : Word → Option (Memory × Option Nat)
  | .num _ => some (m, next)
  | .ref a =>
    match m[a]? with
    | some (.live c) =>
      if c.rc = 0 then some (m, next)
      else if c.rc = 1 then some (m.set a (.dead next c.items), some a)
      else some (m.set a (.live { c with rc := c.rc - 1 }), next)
    | _ => none

/-- One reference less to each word. -/
def unholdAll (m : Memory) (next : Option Nat) : List Word → Option (Memory × Option Nat)
  | [] => some (m, next)
  | w :: ws => (unhold m next w).bind fun r => unholdAll r.1 r.2 ws

/-- Gives back the block of a list that waited. -/
def bury (m : Memory) (o : Nat) : Option Memory :=
  match m[o]? with
  | some (.dead ..) => some (m.set o .free)
  | _ => none

/-- The loop, for `n` turns: it takes the first list that waits, releases its elements, and gives
its block back. -/
def threaded : Nat → Memory → Option Nat → Option Memory
  | _, m, none => some m
  | 0, _, some _ => none
  | n + 1, m, some o =>
    match m[o]? with
    | some (.dead next items) =>
      (unholdAll m next items).bind fun r => (bury r.1 o).bind fun m' => threaded n m' r.2
    | _ => none

/-- A release of `w`, without a stack: at most a turn for each block. -/
def releaseThreaded (m : Memory) (w : Word) : Option Memory :=
  (unhold m none w).bind fun r => threaded m.length r.1 r.2

/-! ## Memory and heap -/

theorem Memory.cell?_heap (m : Memory) (a : Nat) : m.heap.cell? a = m[a]?.bind Block.cell? := by
  simp only [Memory.heap, Heap.cell?, List.getElem?_map]
  cases m[a]? <;> rfl

theorem Memory.heap_set (m : Memory) (a : Nat) (b : Block) :
    Memory.heap (m.set a b) = m.heap.write a b.cell? := List.map_set

theorem Memory.of_live {m : Memory} {a : Nat} {c : Cell} (h : m.heap.cell? a = some c) :
    m[a]? = some (.live c) := by
  rw [Memory.cell?_heap] at h
  cases hb : m[a]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    cases b with
    | live d => cases h; rfl
    | dead _ _ => cases h
    | free => cases h

theorem Heap.memory_heap (h : Heap) : h.memory.heap = h := by
  simp only [Heap.memory, Memory.heap, List.map_map]
  conv => rhs; rw [← List.map_id h]
  exact List.map_congr_left fun o _ => by cases o <;> rfl

/-- How many blocks aren't given back. -/
def Block.busy : Block → Nat
  | .free => 0
  | _ => 1

def Memory.busy (m : Memory) : Nat := (m.map Block.busy).sum

theorem Memory.busy_le (m : Memory) : m.busy ≤ m.length := by
  induction m with
  | nil => exact Nat.le_refl 0
  | cons b m ih =>
    simp only [Memory.busy, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : b.busy ≤ 1 := by cases b <;> simp [Block.busy]
    omega

theorem Memory.busy_set {m : Memory} {a : Nat} {b b' : Block} (h : m[a]? = some b) :
    Memory.busy (m.set a b') + b.busy = m.busy + b'.busy := sum_set _ m a b b' h

theorem set_same {m : Memory} {a : Nat} {b b' : Block} (h : m[a]? = some b) :
    (m.set a b')[a]? = some b' := by
  simp [(List.getElem?_eq_some_iff.1 h).1]

theorem set_other {m : Memory} {a a' : Nat} (h : a ≠ a') (b : Block) :
    (m.set a b)[a']? = m[a']? := List.getElem?_set_ne h

/-! ## The lists that wait -/

/-- The lists that wait from `next` on, and their elements. -/
inductive Waits (m : Memory) : Option Nat → List Nat → List Word → Prop where
  | nil : Waits m none [] []
  | cons {a next items as ws} (ha : m[a]? = some (.dead next items)) (h : Waits m next as ws) :
      Waits m (some a) (a :: as) (items ++ ws)

theorem Waits.dead {m : Memory} {next : Option Nat} {as : List Nat} {ws : List Word}
    (h : Waits m next as ws) : ∀ a ∈ as, ∃ l is, m[a]? = some (.dead l is) := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro a hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, _, ha⟩
    · exact ih a hm

theorem Waits.mono {m m' : Memory} {next : Option Nat} {as : List Nat} {ws : List Word}
    (h : Waits m next as ws) (hm : ∀ a ∈ as, m'[a]? = m[a]?) : Waits m' next as ws := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    exact .cons ((hm _ List.mem_cons_self).trans ha) (ih fun a h => hm a (List.mem_cons_of_mem _ h))

/-- The loop's state: the lists `as` wait from `next` on, with the elements `ws`, and the turn is
at those of `os`. Each is there once, and no other is dead. -/
structure Waiting (m : Memory) (next : Option Nat) (os as : List Nat) (ws : List Word) : Prop where
  waits : Waits m next as ws
  now : ∀ o ∈ os, ∃ l is, m[o]? = some (.dead l is)
  once : (os ++ as).Nodup
  only : ∀ a l is, m[a]? = some (.dead l is) → a ∈ os ++ as

/-- **A reference less, in memory, is one less on the heap.** -/
theorem Waiting.unhold {m : Memory} {next : Option Nat} {os as : List Nat} {ws : List Word}
    {w : Word} {v : Val} {ps : List Pair} (hw : Waiting m next os as ws)
    (g : Good m.heap ((w, v) :: ps)) : ∃ m' next' as',
      Builds.unhold m next w = some (m', next') ∧ m'.heap = (letGo m.heap w).1 ∧
        Waiting m' next' os as' ((letGo m.heap w).2 ++ ws) ∧ (∀ o ∈ os, m'[o]? = m[o]?) ∧
          m'.busy = m.busy := by
  cases w with
  | num n => exact ⟨m, next, as, rfl, rfl, hw, fun _ _ => rfl, rfl⟩
  | ref a =>
    obtain ⟨c, vs, hc, _⟩ := (g.reads _ List.mem_cons_self).items
    have ha := Memory.of_live hc
    -- The list isn't one that waits.
    have hne : ∀ o ∈ os ++ as, a ≠ o := by
      rintro o hm rfl
      obtain ⟨l, is, hd⟩ := (List.mem_append.1 hm).elim (hw.now a) (hw.waits.dead a)
      rw [ha] at hd; cases hd
    simp only [Builds.unhold, letGo, ha, hc]
    by_cases h0 : c.rc = 0
    · simp only [h0, ite_true]
      exact ⟨m, next, as, rfl, rfl, hw, fun _ _ => rfl, rfl⟩
    by_cases h1 : c.rc = 1
    · simp only [h1, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨_, _, a :: as, rfl, Memory.heap_set .., ⟨.cons (set_same ha) (hw.waits.mono
        fun o hm => set_other (hne o (List.mem_append_right _ hm)) _), fun o hm => ?_, ?_, ?_⟩,
        fun o hm => set_other (hne o (List.mem_append_left _ hm)) _, ?_⟩
      · obtain ⟨l, is, hd⟩ := hw.now o hm
        exact ⟨l, is, (set_other (hne o (List.mem_append_left _ hm)) _).trans hd⟩
      · refine (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨fun hm => hne a hm rfl, hw.once⟩)
      · intro o l is hd
        by_cases he : a = o
        · subst he; simp
        · rw [set_other he] at hd
          have := hw.only o l is hd
          simp only [List.mem_append, List.mem_cons] at this ⊢
          exact this.imp id .inr
      · have := Memory.busy_set (b' := .dead next c.items) ha
        simp only [Block.busy] at this
        omega
    · simp only [h0, h1, ite_false]
      refine ⟨_, _, as, rfl, Memory.heap_set .., ⟨hw.waits.mono
        fun o hm => set_other (hne o (List.mem_append_right _ hm)) _, fun o hm => ?_, hw.once,
        fun o l is hd => ?_⟩, fun o hm => set_other (hne o (List.mem_append_left _ hm)) _, ?_⟩
      · obtain ⟨l, is, hd⟩ := hw.now o hm
        exact ⟨l, is, (set_other (hne o (List.mem_append_left _ hm)) _).trans hd⟩
      · by_cases he : a = o
        · subst he; rw [set_same ha] at hd; cases hd
        · rw [set_other he] at hd; exact hw.only o l is hd
      · have := Memory.busy_set (b' := .live { c with rc := c.rc - 1 }) ha
        simp only [Block.busy] at this
        omega

/-- What releases of `items` leave to release. -/
theorem Waiting.unholdAll {os : List Nat} {ps : List Pair} (items : List Word) :
    ∀ {m : Memory} {next : Option Nat} {as : List Nat} {ws : List Word} {us vs : List Val},
      items.length = us.length → ws.length = vs.length → Waiting m next os as ws →
      Good m.heap (items.zip us ++ (ws.zip vs ++ ps)) → ∃ m' next' as' ws' vs',
        Builds.unholdAll m next items = some (m', next') ∧ ws'.length = vs'.length ∧
          Waiting m' next' os as' ws' ∧ Good m'.heap (ws'.zip vs' ++ ps) ∧
          release m.heap (items ++ ws) = release m'.heap ws' ∧ (∀ o ∈ os, m'[o]? = m[o]?) ∧
          m'.busy = m.busy := by
  induction items with
  | nil =>
    intro m next as ws us vs _ hl hw g
    exact ⟨m, next, as, ws, vs, rfl, hl, hw, by simpa using g, rfl, fun _ _ => rfl, rfl⟩
  | cons w items ih =>
    intro m next as ws us vs hlen hl hw g
    cases us with
    | nil => simp at hlen
    | cons u us =>
      obtain ⟨m₁, next₁, as₁, h₁, hh, hw₁, ho₁, hb₁⟩ := hw.unhold g
      obtain ⟨ks, hk, g₁, _⟩ := g.letGo
      rw [← hh] at g₁
      obtain ⟨m₂, next₂, as₂, ws₂, vs₂, h₂, hl₂, hw₂, g₂, hr₂, ho₂, hb₂⟩ :=
        ih (us := us) (vs := ks ++ vs) (by simpa using hlen) (by simp [hk, hl]) hw₁ (g₁.perm (by
          rw [List.zip_append hk, List.append_assoc]
          exact List.perm_append_comm_assoc _ _ _))
      refine ⟨m₂, next₂, as₂, ws₂, vs₂, by simp only [Builds.unholdAll, h₁, Option.bind_some, h₂],
        hl₂, hw₂, g₂, ?_, fun o hm => (ho₂ o hm).trans (ho₁ o hm), hb₂.trans hb₁⟩
      rw [← hr₂, List.cons_append, release_cons, hh]
      exact release_perm (List.perm_append_comm_assoc _ _ _)

/-- The loop, from a state where the elements of the lists that wait are to release. -/
theorem Waiting.threaded {ps : List Pair} (n : Nat) :
    ∀ {m : Memory} {next : Option Nat} {as : List Nat} {ws : List Word} {vs : List Val},
      m.busy ≤ n → ws.length = vs.length → Waiting m next [] as ws →
      Good m.heap (ws.zip vs ++ ps) → ∃ m', Builds.threaded n m next = some m' ∧
        m'.heap = release m.heap ws ∧ ∀ (a : Nat) l is, m'[a]? ≠ some (.dead l is) := by
  induction n with
  | zero =>
    intro m next as ws vs hn _ hw _
    cases hw.waits with
    | nil =>
      refine ⟨m, by simp [Builds.threaded], (release_nil _).symm, fun a l is hd => ?_⟩
      simpa using hw.only a l is hd
    | cons ha _ =>
      have := Memory.busy_set (b' := .free) ha
      simp only [Block.busy] at this
      omega
  | succ n ih =>
    intro m next as ws vs hn hl hw g
    obtain ⟨waits, _, once, only⟩ := hw
    cases waits with
    | nil =>
      refine ⟨m, by simp [Builds.threaded], (release_nil _).symm, fun a l is hd => ?_⟩
      simpa using only a l is hd
    | @cons o next items as ws ha hs =>
      -- The turn is at `o`.
      have hw : Waiting m next [o] as ws := ⟨hs, fun a hm => by
        obtain rfl := List.mem_singleton.1 hm; exact ⟨_, _, ha⟩, by simpa using once,
        fun a l is hd => by simpa using only a l is hd⟩
      have hvs : vs = vs.take items.length ++ vs.drop items.length :=
        (List.take_append_drop _ _).symm
      simp only [List.length_append] at hl
      have hl₁ : items.length = (vs.take items.length).length := by simp; omega
      rw [hvs, List.zip_append hl₁, List.append_assoc] at g
      obtain ⟨m₁, next₁, as₁, ws₁, vs₁, h₁, hl₂, hw₁, g₁, hr, ho, hb⟩ :=
        hw.unholdAll items hl₁ (by simp; omega) g
      have ho := (ho o (by simp)).trans ha
      have hheap : Memory.heap (m₁.set o .free) = m₁.heap := by
        rw [Memory.heap_set]
        refine List.ext_getElem? fun a => ?_
        by_cases he : o = a
        · subst he
          simp [Memory.heap, (List.getElem?_eq_some_iff.1 ho).1, Block.cell?,
            (List.getElem?_eq_some_iff.1 ho).2]
        · simp [Heap.write, List.getElem?_set_ne he]
      have hnot : o ∉ as₁ := (List.nodup_cons.1 hw₁.once).1
      have hw₂ : Waiting (m₁.set o .free) next₁ [] as₁ ws₁ := by
        refine ⟨hw₁.waits.mono fun a hm => set_other (fun (he : o = a) => hnot (he ▸ hm)) _,
          by simp, (List.nodup_cons.1 hw₁.once).2, fun a l is hd => ?_⟩
        by_cases he : o = a
        · subst he; rw [set_same ho] at hd; cases hd
        · rw [set_other he] at hd
          have := hw₁.only a l is hd
          simpa [Ne.symm he] using this
      have hbusy := Memory.busy_set (b' := .free) ho
      simp only [Block.busy] at hbusy
      obtain ⟨m', h₂, hr₂, hd⟩ := ih (by omega) hl₂ hw₂ (by rw [hheap]; exact g₁)
      refine ⟨m', ?_, by rw [hr₂, hheap, hr], hd⟩
      simp only [Builds.threaded, ha, h₁, Option.bind_some, bury, ho, h₂]

/-- **Freeing without a stack.** When the counts are right, the loop ends, within a turn for each
block of memory. It reads no list that waits or is given back, and gives back no block that didn't
wait. It leaves the heap that `release` does, where every other word that code holds stands for
what it did, and no list is left waiting. -/
theorem threaded_release {h : Heap} {w : Word} {v : Val} {ps : List Pair}
    (g : Good h ((w, v) :: ps)) : ∃ m, releaseThreaded h.memory w = some m ∧
      m.heap = release h [w] ∧ Good m.heap ps ∧ Keeps h m.heap ps ∧
        ∀ (a : Nat) l is, m[a]? ≠ some (.dead l is) := by
  have hmem : ∀ (a : Nat) l is, h.memory[a]? ≠ some (.dead l is) := by
    intro a l is
    simp only [Heap.memory, List.getElem?_map]
    rcases h[a]? with _ | (_ | _) <;> simp
  have hw : Waiting h.memory none [] [] [] := ⟨.nil, by simp, by simp, fun a l is hd =>
    absurd hd (hmem a l is)⟩
  have g' : Good h.memory.heap ((w, v) :: ps) := by rw [Heap.memory_heap]; exact g
  obtain ⟨m₁, next, as, h₁, hh, hw₁, _, hb⟩ := hw.unhold g'
  obtain ⟨vs, hl, g₁, _⟩ := g'.letGo
  rw [← hh] at g₁
  obtain ⟨m, h₂, hr, hd⟩ := Waiting.threaded h.memory.length (vs := vs)
    (by rw [hb]; exact Memory.busy_le _) (by simpa using hl) hw₁ (by simpa using g₁)
  have hr : m.heap = release h [w] := by
    rw [hr, hh, Heap.memory_heap, release_cons]
  have := Good.release (rs := [(w, v)]) (ps := ps) g
  refine ⟨m, by simp only [releaseThreaded, h₁, Option.bind_some, h₂], hr, ?_, ?_, hd⟩ <;> rw [hr]
  · exact this.1
  · exact this.2

/-! ## Examples -/

/-- A chain of three, whose last another list holds too. -/
def chain : Heap :=
  [some ⟨1, [.num 1, .ref 1]⟩, some ⟨1, [.num 2, .ref 2]⟩, some ⟨2, [.num 3]⟩, some ⟨1, [.ref 2]⟩]

example : releaseThreaded chain.memory (.ref 0) =
    some [.free, .free, .live ⟨1, [.num 3]⟩, .live ⟨1, [.ref 2]⟩] := by decide

/-- A list whose elements are twice the same list, which is freed once. -/
example : releaseThreaded (Heap.memory [some ⟨1, [.ref 1, .ref 1]⟩, some ⟨2, []⟩]) (.ref 0) =
    some [.free, .free] := by decide

/-- Counts that are too low: the loop reads the count of a list that waits. -/
example : releaseThreaded (Heap.memory [some ⟨1, [.ref 1, .ref 1]⟩, some ⟨1, []⟩]) (.ref 0) =
    none := by decide

/-- The one of a value that holds itself, which a count never frees (cycles are collected
elsewhere): the loop stops at it, with its count down. -/
example : releaseThreaded (Heap.memory [some ⟨2, [.ref 0]⟩]) (.ref 0) =
    some [.live ⟨1, [.ref 0]⟩] := by decide

end Builds

end Stilt
