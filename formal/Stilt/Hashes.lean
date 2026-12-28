/-!
# Equal values have equal hashes

A map finds a key by its hash and then by `==`, so a hash must be equal for equal keys, or the
map loses the key (traits.prelude-traits). The hash of a type is unspecified, but the law isn't,
and it isn't free where two values can be equal and differ: two sets are equal in any order of
their elements, two deques however they split them, and `0.0 == -0.0`. This file proves the law
for each way that `std` builds a hash from the hashes of parts:

- a record, a tuple, a variant or a list combines the hashes of its parts in order, so it keeps
  the law whatever the combination is (`parts_law`);
- a set adds the hashes of its elements, and keeps the law because a sum has no order
  (`set_law`); a combination that has one breaks it (`ordered_breaks`);
- a heap has only its elements' `compare` to be equal by, and hashes its number of elements, which
  keeps the law whatever `compare` is (`heap_law`). A hash of the elements would keep it only where
  `compare` gives `Equal` for no two of different hashes (`elements_law`): an `Ord` that compares
  one field of a record breaks it (`one_field_breaks`), and a map with a heap for a key loses it.
-/

namespace Stilt.Hashes

variable {α : Type}

/-- The law that an `Eq` and a `Hash` keep together (traits.prelude-traits). -/
def Law (eq : α → α → Bool) (hash : α → UInt64) : Prop := ∀ x y, eq x y = true → hash x = hash y

/-- Two lists of parts are equal when they are part by part. -/
def partsEq (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && partsEq eq xs ys
  | _, _ => false

/-- Structural `Eq` and `Hash` keep the law when the types of the parts do, whatever function
combines the parts' hashes (traits.prelude-traits). -/
theorem parts_law {eq : α → α → Bool} {hash : α → UInt64} (law : Law eq hash)
    (combine : List UInt64 → UInt64) :
    Law (partsEq eq) fun xs => combine (xs.map hash) := by
  intro xs ys h
  refine congrArg combine ?_
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp [partsEq] at h
  | cons x xs ih => cases ys with
    | nil => simp [partsEq] at h
    | cons y ys =>
        simp only [partsEq, Bool.and_eq_true] at h
        simp [law x y h.1, ih ys h.2]

/-- Two sets are equal when they have as many elements and each of the first is in the second
(traits.map-equality). -/
def setEq (eq : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && xs.all fun x => ys.any (eq x)

/-- A set's hash: the sum of its elements' hashes. -/
def sum (hash : α → UInt64) : List α → UInt64
  | [] => 0
  | x :: xs => hash x + sum hash xs

theorem sum_middle (hash : α → UInt64) (as bs : List α) (b : α) :
    sum hash (as ++ b :: bs) = hash b + sum hash (as ++ bs) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.cons_append, sum, ih]
      ac_rfl

/-- Equal sets have equal hashes, in whatever order each holds its elements
(traits.prelude-traits, traits.map-equality). The first set holds no two equal elements, as a
set does, and `==` on elements is symmetric and transitive.

Missing from traits.prelude-traits: that the impls of the program keep the law, which is the
program's task, and floats, which have no `Hash`. -/
theorem set_law {eq : α → α → Bool} {hash : α → UInt64} (law : Law eq hash)
    (symm : ∀ x y, eq x y = true → eq y x = true)
    (trans : ∀ x y z, eq x y = true → eq y z = true → eq x z = true)
    {xs ys : List α} (distinct : xs.Pairwise fun x y => eq x y = false)
    (h : setEq eq xs ys = true) : sum hash xs = sum hash ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [setEq] at h
  | cons x xs ih =>
      simp only [setEq, List.all_cons, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
        List.all_eq_true] at h
      obtain ⟨len, ⟨y, hy, hxy⟩, rest⟩ := h
      obtain ⟨as, bs, rfl⟩ := List.append_of_mem hy
      rw [sum_middle, sum, law x y hxy]
      rw [ih (ys := as ++ bs) (List.pairwise_cons.mp distinct).2]
      simp only [setEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true]
      refine ⟨by simp only [List.length_cons, List.length_append] at len ⊢; omega, ?_⟩
      intro x' hx'
      obtain ⟨y', hy', h'⟩ := rest x' hx'
      refine ⟨y', ?_, h'⟩
      rcases List.mem_append.mp hy' with m | m
      · exact List.mem_append_left _ m
      · rcases List.mem_cons.mp m with rfl | m
        · have := trans x y' x' hxy (symm _ _ h')
          rw [(List.pairwise_cons.mp distinct).1 x' hx'] at this
          cases this
        · exact List.mem_append_right _ m

/-- A hash that takes the elements in order breaks the law: the sets of 1 and 2 are equal in
both orders, and hash apart. -/
theorem ordered_breaks :
    let hash (xs : List UInt64) := xs.foldl (fun h x => h * 31 + x) 0
    setEq (· == ·) [1, 2] [2, 1] = true ∧ hash [1, 2] ≠ hash [2, 1] := by decide

/-- Two lists compare as equal when they do element by element. -/
def compareEq (compare : α → α → Ordering) : List α → List α → Bool :=
  partsEq fun x y => compare x y == .eq

/-- Lists that are equal part by part have one length, whatever compares the parts. -/
theorem partsEq_length {eq : α → α → Bool} :
    ∀ {xs ys : List α}, partsEq eq xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [partsEq] at h
  | _ :: _, [], h => by simp [partsEq] at h
  | _ :: _, _ :: _, h => by
      simp only [partsEq, Bool.and_eq_true] at h
      simp [partsEq_length h.2]

/-- A heap, which compares as the list of its elements in ascending order by `compare`, and whose
hash depends on how many it has, keeps the law under any `compare` at all (std.heap,
traits.prelude-traits).

Missing from std.heap: its functions, their costs, and its `Ord` and `Show`. -/
theorem heap_law {compare : α → α → Ordering} (hash : Nat → UInt64) {sorted : List α → List α}
    (keeps : ∀ xs, (sorted xs).length = xs.length) :
    Law (fun xs ys => compareEq compare (sorted xs) (sorted ys)) fun xs => hash xs.length := by
  intro xs ys h
  have := partsEq_length h
  rw [keeps, keeps] at this
  exact congrArg hash this

/-- A hash of the elements keeps it only where `compare` gives `Equal` for no two elements of
different hashes. -/
theorem elements_law {compare : α → α → Ordering} {hash : α → UInt64}
    (law : Law (fun x y => compare x y == .eq) hash) (combine : List UInt64 → UInt64)
    (sorted : List α → List α) :
    Law (fun xs ys => compareEq compare (sorted xs) (sorted ys))
      fun xs => combine ((sorted xs).map hash) :=
  fun xs ys h => parts_law law combine (sorted xs) (sorted ys) h

/-- Tasks with a priority and a name, ordered by priority alone, with the structural `Hash`: two
heaps of one task are `==`, and their elements hash apart. -/
theorem one_field_breaks :
    let compare (x y : UInt64 × UInt64) : Ordering := Ord.compare x.1 y.1
    let hash (x : UInt64 × UInt64) : UInt64 := x.1 * 31 + x.2
    let hashAll (xs : List UInt64) : UInt64 := xs.foldl (fun h x => h * 31 + x) 7
    compareEq compare [(1, 10)] [(1, 20)] = true ∧
      hashAll ([(1, 10)].map hash) ≠ hashAll ([(1, 20)].map hash) := by decide

end Stilt.Hashes
