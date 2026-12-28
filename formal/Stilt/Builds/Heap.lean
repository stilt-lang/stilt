import Stilt.Builds.ByValue

/-!
# The heap

Lists on a heap, each with a count of the references to it. A copy counts one more, a release one
less, and a list whose last reference is released is freed, with a reference less to each list that
it holds. A count of 0 marks a list that is part of the program, as a constant's is, which nothing
counts or frees.
-/

namespace Stilt

namespace Builds

/-- A word: a number, or the address of a list. -/
inductive Word where
  | num (n : Int64)
  | ref (a : Nat)
deriving DecidableEq, Repr

instance : Inhabited Word := ⟨.num 0⟩

/-- The number that a word is, 0 for a list. -/
def Word.toNum : Word → Int64
  | .num n => n
  | .ref _ => 0

/-- A list on the heap: its count and its elements. -/
structure Cell where
  rc : Nat
  items : List Word
deriving DecidableEq, Repr

/-- The heap: the list at each address, or nothing where one was freed. -/
abbrev Heap := List (Option Cell)

/-- The list at an address, if it was made and isn't freed. -/
def Heap.cell? (h : Heap) (a : Nat) : Option Cell := (h[a]?).join

/-- The heap with the list at `a` replaced, or freed. -/
abbrev Heap.write (h : Heap) (a : Nat) (c : Option Cell) : Heap := h.set a c

/-- Counts one reference more to a word's list. -/
def dup (h : Heap) : Word → Heap
  | .num _ => h
  | .ref a =>
    match h.cell? a with
    | some c => if c.rc = 0 then h else h.write a (some { c with rc := c.rc + 1 })
    | none => h

/-- Counts one reference more to each word of a list. -/
def dupAll (h : Heap) (ws : List Word) : Heap := ws.foldl dup h

/-- How many elements a cell holds. -/
def sizeOf? : Option Cell → Nat
  | none => 0
  | some c => c.items.length

/-- How many words the heap's lists hold. -/
def Heap.size (h : Heap) : Nat := (h.map sizeOf?).sum

/-- Counts one reference less to the first word of `ws`, and goes on with the others and with the
elements of the list that this frees, for `n` words. -/
def releaseN : Nat → Heap → List Word → Heap
  | 0, h, _ => h
  | _ + 1, h, [] => h
  | n + 1, h, .num _ :: ws => releaseN n h ws
  | n + 1, h, .ref a :: ws =>
    match h.cell? a with
    | none => releaseN n h ws
    | some c =>
      if c.rc = 0 then releaseN n h ws
      else if c.rc = 1 then releaseN n (h.write a none) (c.items ++ ws)
      else releaseN n (h.write a (some { c with rc := c.rc - 1 })) ws

/-- Releases the references `ws`. The number of words it goes through is at most those of `ws` and
of every list of the heap, since a list that it frees leaves the heap. -/
def release (h : Heap) (ws : List Word) : Heap := releaseN (ws.length + h.size) h ws

/-- The list `items`, new, at the end of the heap, with one reference to it. -/
def alloc (h : Heap) (items : List Word) : Heap × Word := (h ++ [some ⟨1, items⟩], .ref h.length)

/-- The elements of the list that a word names, none for a number. -/
def Word.items (h : Heap) : Word → List Word
  | .num _ => []
  | .ref a => ((h.cell? a).map (·.items)).getD []

/-- The test of a write: the list as it is when nothing else holds it, and otherwise a copy, whose
elements each have a reference more, in place of this reference to it. A number gives an empty
list. -/
def own (h : Heap) : Word → Heap × Word
  | .num _ => alloc h []
  | .ref a =>
    match h.cell? a with
    | none => alloc h []
    | some c =>
      if c.rc = 1 then (h, .ref a)
      else
        let r := alloc (dupAll h c.items) c.items
        (release r.1 [.ref a], r.2)

/-- The words `ws` in the list at `a`, in place of what it held: a reference more to each comes
first, and what the list held is released last. -/
def refill (h : Heap) (a : Nat) (ws : List Word) : Heap :=
  match (dupAll h ws).cell? a with
  | none => dupAll h ws
  | some c => release ((dupAll h ws).write a (some { c with items := ws })) c.items

/-! ## Sums over the heap -/

/-- How many elements of a cell are the word `w`. -/
def countIn (w : Word) : Option Cell → Nat
  | none => 0
  | some c => c.items.count w

/-- How many references to the list at `a` the lists of the heap hold. -/
def Heap.refs (h : Heap) (a : Nat) : Nat := (h.map (countIn (.ref a))).sum

/-- What a sum over a list gives once one term is replaced. -/
theorem sum_set {α : Type} (f : α → Nat) (xs : List α) (i : Nat) (x y : α)
    (h : xs[i]? = some x) : ((xs.set i y).map f).sum + f x = (xs.map f).sum + f y := by
  induction xs generalizing i with
  | nil => simp at h
  | cons z zs ih =>
    cases i with
    | zero => simp at h; subst h; simp; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem Heap.cell?_eq_some {h : Heap} {a : Nat} {c : Cell} :
    h.cell? a = some c ↔ h[a]? = some (some c) := by
  unfold Heap.cell?
  cases h[a]? <;> simp

theorem Heap.cell?_lt {h : Heap} {a : Nat} {c : Cell} (hc : h.cell? a = some c) :
    a < h.length := by
  rw [Heap.cell?_eq_some] at hc
  exact (List.getElem?_eq_some_iff.1 hc).1

theorem Heap.cell?_write_same {h : Heap} {a : Nat} {c : Cell} (hc : h.cell? a = some c)
    (o : Option Cell) : (h.write a o).cell? a = o := by
  simp [Heap.cell?, Heap.write, Heap.cell?_lt hc]

theorem Heap.cell?_write_ne {h : Heap} {a b : Nat} (hb : b ≠ a) (o : Option Cell) :
    (h.write a o).cell? b = h.cell? b := by
  simp [Heap.cell?, Heap.write, Ne.symm hb]

/-- The references that the heap's lists hold, once the list at `a` is replaced. -/
theorem Heap.refs_write {h : Heap} {a : Nat} {c : Cell} (hc : h.cell? a = some c)
    (o : Option Cell) (b : Nat) :
    (h.write a o).refs b + c.items.count (.ref b) = h.refs b + countIn (.ref b) o :=
  sum_set _ h a _ o (Heap.cell?_eq_some.1 hc)

theorem Heap.size_write {h : Heap} {a : Nat} {c : Cell} (hc : h.cell? a = some c)
    (o : Option Cell) : (h.write a o).size + c.items.length = h.size + sizeOf? o :=
  sum_set _ h a _ o (Heap.cell?_eq_some.1 hc)

/-- The references that one list holds are among those that the heap's lists hold. -/
theorem Heap.count_le_refs {h : Heap} {a : Nat} {c : Cell} (hc : h.cell? a = some c) (b : Nat) :
    c.items.count (.ref b) ≤ h.refs b := by
  have := Heap.refs_write hc none b
  simp only [countIn] at this
  omega

/-! ## The unfolding of a release -/

theorem release_nil (h : Heap) : release h [] = h := by
  unfold release
  cases h.size <;> simp [releaseN]

theorem release_num (h : Heap) (n : Int64) (ws : List Word) :
    release h (.num n :: ws) = release h ws := by
  unfold release
  rw [List.length_cons, show ws.length + 1 + h.size = (ws.length + h.size) + 1 by omega, releaseN]

theorem release_ref (h : Heap) (a : Nat) (ws : List Word) :
    release h (.ref a :: ws) =
      match h.cell? a with
      | none => release h ws
      | some c =>
        if c.rc = 0 then release h ws
        else if c.rc = 1 then release (h.write a none) (c.items ++ ws)
        else release (h.write a (some { c with rc := c.rc - 1 })) ws := by
  unfold release
  rw [List.length_cons, show ws.length + 1 + h.size = (ws.length + h.size) + 1 by omega, releaseN]
  cases hc : h.cell? a with
  | none => rfl
  | some c =>
    have h₁ := Heap.size_write hc none
    have h₂ := Heap.size_write hc (some { c with rc := c.rc - 1 })
    simp only [sizeOf?] at h₁ h₂
    simp only [List.length_append]
    rw [show c.items.length + ws.length + (h.write a none).size = ws.length + h.size by omega,
      show (h.write a (some { c with rc := c.rc - 1 })).size = h.size by omega]

end Builds

end Stilt
