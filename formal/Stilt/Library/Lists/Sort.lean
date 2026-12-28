import Stilt.Library.Lists.Slices

/-!
# Sorting

`sorted_with(cmp)` is the top-down merge sort of `std/prelude.lt` (std.list-sorting). Whatever
`cmp` answers, it gives every element of the list once (`sortedWith_perm`). When `cmp` is a
total preorder, it gives them in order (`sortedWith_sorted`), and elements that compare
`Equal` keep their order (`sortedWith_stable`). Only one list is in order and stable
(`stable_unique`), so every sort of the library that is gives the same list, however it
compares: `sorted_by` and `sorted_desc_by`, which are native, among them.
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] {T K : Type}

theorem get_lt {xs : List T} {i : Int} {x : T} (h : get xs i = some x) : 0 ≤ i ∧ i < len xs := by
  by_cases hi : 0 ≤ i ∧ i < len xs
  · exact hi
  · rw [get_eq_none.2 hi] at h; cases h

/-- The `loop` of `merge_sorted`. -/
def mergeLoop (left right : List T) (cmp : T → T → m Ordering) (i j : Int) (out : List T) :
    m (List T) :=
  match _hx : get left i with
  | none => pure (concat (concat out (skip left i)) (skip right j))
  | some x =>
    match _hy : get right j with
    | none => pure (concat (concat out (skip left i)) (skip right j))
    | some y => do
      if (← cmp y x) = .lt then mergeLoop left right cmp i (j + 1) (push out y)
      else mergeLoop left right cmp (i + 1) j (push out x)
termination_by (len left - i).toNat + (len right - j).toNat
decreasing_by
  all_goals (have := get_lt _hx; have := get_lt _hy; omega)

/-- `merge_sorted(left, right, cmp)`. -/
def mergeSorted (left right : List T) (cmp : T → T → m Ordering) : m (List T) :=
  mergeLoop left right cmp 0 0 []

/-- `xs.sorted_with(cmp)`. -/
def sortedWith (xs : List T) (cmp : T → T → m Ordering) : m (List T) := do
  if _h : len xs ≤ 1 then return xs
  let half := (len xs).tdiv 2
  mergeSorted (← sortedWith (take xs half) cmp) (← sortedWith (skip xs half) cmp) cmp
termination_by xs.length
decreasing_by
  all_goals
    simp only [take_eq, skip_eq, List.length_take, List.length_drop, len, half_natCast,
      Int.toNat_natCast] at *
    omega

/-- The sort that `sorted_by` (`desc` false) and `sorted_desc_by` (`desc` true) give, native:
they call `key` once on each element, in order, before they sort (std.callbacks), and a pair stays
before another when its key isn't after the other's. -/
def sortedBy [Ord K] (desc : Bool) (xs : List T) (key : T → m K) : m (List T) := do
  let ks ← xs.mapM key
  return ((ks.zip xs).mergeSort fun a b =>
    (if desc then compare b.1 a.1 else compare a.1 b.1).isLE).map Prod.snd

section
variable (cmp : T → T → Ordering)

/-- Whether `x` stays before `y` when it comes first. -/
def stays (x y : T) : Bool := cmp y x != .lt

theorem mergeLoop_pure (left right : List T) (i j : Nat) (out : List T) :
    Id.run (mergeLoop left right (fun a b => pure (cmp a b)) i j out) =
      out ++ (left.drop i).merge (right.drop j) (stays cmp) := by
  induction hn : (left.length - i) + (right.length - j) using Nat.strongRecOn
    generalizing i j out with
  | _ n ih =>
    rw [mergeLoop]
    split
    · rename_i hx
      rw [get_natCast, List.getElem?_eq_none_iff] at hx
      simp [concat_eq, skip_eq, List.drop_eq_nil_of_le hx]
    · rename_i x hx
      rw [get_natCast] at hx
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      split
      · rename_i hy
        rw [get_natCast, List.getElem?_eq_none_iff] at hy
        simp [concat_eq, skip_eq, List.drop_eq_nil_of_le hy]
      · rename_i y hy
        rw [get_natCast] at hy
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons]
        simp only [pure_bind]
        by_cases h : cmp right[j] left[i] = .lt
        · have := ih _ (by omega) i (j + 1) (push out right[j]) rfl
          simp only [Int.natCast_add, Int.cast_ofNat_Int] at this
          rw [ite_eq_left h, this, ite_eq_right (by simp [stays, h])]
          rw [← List.drop_eq_getElem_cons hi]
          simp [push]
        · have := ih _ (by omega) (i + 1) j (push out left[i]) rfl
          simp only [Int.natCast_add, Int.cast_ofNat_Int] at this
          rw [ite_eq_right h, this, ite_eq_left (by simp [stays, h])]
          rw [← List.drop_eq_getElem_cons hj]
          simp [push]

/-- `sorted_with(cmp)` of a comparison that only computes. -/
def sorted (xs : List T) : List T := Id.run (sortedWith xs fun a b => pure (cmp a b))

theorem sorted_short {xs : List T} (h : xs.length ≤ 1) : sorted cmp xs = xs := by
  rw [sorted, sortedWith, dite_eq_left (by simp only [len]; omega)]; rfl

/-- A longer list is the merge of its two halves, sorted. -/
theorem sorted_long {xs : List T} (h : 1 < xs.length) :
    sorted cmp xs =
      (sorted cmp (xs.take (xs.length / 2))).merge (sorted cmp (xs.drop (xs.length / 2)))
        (stays cmp) := by
  have ht : ((len xs).tdiv 2).toNat = xs.length / 2 := by
    rw [len, half_natCast, Int.toNat_natCast]
  rw [sorted, sortedWith, dite_eq_right (by simp only [len]; omega)]
  simp only [take_eq, skip_eq, ht, mergeSorted, Id.run_bind]
  exact (mergeLoop_pure cmp _ _ 0 0 []).trans (by simp [sorted])

/-- What holds of a short list, and of the merge of two lists it holds of, holds of the sort:
the induction of the merge sort. -/
theorem sorted_induction {P : List T → List T → Prop}
    (short : ∀ xs : List T, xs.length ≤ 1 → P xs xs)
    (merge : ∀ xs ys xs' ys', P xs xs' → P ys ys' →
      P (xs ++ ys) (xs'.merge ys' (stays cmp))) (xs : List T) : P xs (sorted cmp xs) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    by_cases h : xs.length ≤ 1
    · rw [sorted_short cmp h]; exact short xs h
    · rw [sorted_long cmp (by omega)]
      have := merge _ _ _ _
        (ih _ (by simp only [List.length_take]; omega) (xs.take (xs.length / 2)) rfl)
        (ih _ (by simp only [List.length_drop]; omega) (xs.drop (xs.length / 2)) rfl)
      rwa [List.take_append_drop] at this

/-- Whatever `cmp` answers, `sorted_with` gives every element of the receiver exactly once
(std.list-sorting). -/
theorem sortedWith_perm (xs : List T) : (sorted cmp xs).Perm xs :=
  sorted_induction cmp (P := fun xs ys => ys.Perm xs) (fun _ _ => .refl _)
    (fun _ _ _ _ h h' => (List.merge_perm_append _).trans (h.append h')) xs

variable [Std.TransCmp cmp]

theorem stays_iff {x y : T} : stays cmp x y = true ↔ (cmp x y).isLE := by
  rw [stays, Std.OrientedCmp.eq_swap (cmp := cmp) (a := y) (b := x)]
  cases cmp x y <;> decide

/-- In the order that `cmp` gives. -/
def InOrder (xs : List T) : Prop := xs.Pairwise fun a b => (cmp a b).isLE

theorem InOrder.merge {xs ys : List T} (h : InOrder cmp xs) (h' : InOrder cmp ys) :
    InOrder cmp (xs.merge ys (stays cmp)) := by
  have := List.pairwise_merge (le := stays cmp) (l₁ := xs) (l₂ := ys)
    (fun a b c hab hbc => (stays_iff cmp).2
      (Std.TransCmp.isLE_trans ((stays_iff cmp).1 hab) ((stays_iff cmp).1 hbc)))
    (fun a b => by
      have := Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)
      simp only [stays, this]
      cases cmp a b <;> rfl)
    (h.imp fun h => (stays_iff cmp).2 h) (h'.imp fun h => (stays_iff cmp).2 h)
  exact this.imp fun h => (stays_iff cmp).1 h

omit [Std.TransCmp cmp] in
theorem InOrder.short {xs : List T} (h : xs.length ≤ 1) : InOrder cmp xs := by
  match xs, h with
  | [], _ => exact .nil
  | [x], _ => exact List.pairwise_singleton _ _

/-- Of a total preorder, `sorted_with` gives the elements in the order that `cmp` gives
(std.list-sorting). -/
theorem sortedWith_sorted (xs : List T) : InOrder cmp (sorted cmp xs) :=
  sorted_induction cmp (P := fun _ ys => InOrder cmp ys) (fun _ h => .short cmp h)
    (fun _ _ _ _ h h' => h.merge cmp h') xs

/-- The elements that compare `Equal` to `c`. -/
def equals (c : T) (xs : List T) : List T := xs.filter fun x => cmp c x == .eq

theorem equals_merge (c : T) (xs ys : List T) (h : InOrder cmp xs) :
    equals cmp c (xs.merge ys (stays cmp)) = equals cmp c xs ++ equals cmp c ys := by
  induction xs generalizing ys with
  | nil => simp [equals]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [equals]
    | cons y ys ihy =>
      rw [List.cons_merge_cons]
      by_cases hs : stays cmp x y
      · rw [ite_eq_left hs]
        simp only [equals, List.filter_cons] at *
        rw [ihx _ (List.pairwise_cons.1 h).2]
        simp only [List.filter_cons]
        split <;> simp
      · rw [ite_eq_right hs]
        have hlt : cmp y x = .lt := by simpa [stays] using hs
        simp only [equals] at *
        rw [List.filter_cons, ihy]
        by_cases hc : cmp c y == .eq
        · have : (x :: xs).filter (fun x => cmp c x == .eq) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have hxa : (cmp x a).isLE := by
              rcases List.mem_cons.1 ha with rfl | ha
              · simp [Std.ReflCmp.compare_self]
              · exact (List.pairwise_cons.1 h).1 a ha
            have hya : cmp y a = .lt := Std.TransCmp.lt_of_lt_of_isLE hlt hxa
            have hca : cmp c a = .lt := by
              rw [Std.TransCmp.congr_left (eq_of_beq hc)]; exact hya
            simp [hca]
          rw [this]
          simp [hc]
        · simp [hc]

/-- Elements that compare `Equal` keep their order, so the sort is stable (std.list-sorting). -/
theorem sortedWith_stable (c : T) (xs : List T) :
    equals cmp c (sorted cmp xs) = equals cmp c xs := by
  refine (sorted_induction cmp
    (P := fun xs ys => InOrder cmp ys ∧ equals cmp c ys = equals cmp c xs)
    (fun _ h => ⟨.short cmp h, rfl⟩) (fun xs ys xs' ys' h h' => ⟨h.1.merge cmp h'.1, ?_⟩) xs).2
  rw [equals_merge cmp c xs' ys' h.1, h.2, h'.2]
  simp [equals]

/-- Two lists in order that hold, for each element, the elements equal to it in one order are
one list. So a stable sort has one result, whatever its algorithm. -/
theorem stable_unique {xs ys : List T} (hx : InOrder cmp xs) (hy : InOrder cmp ys)
    (h : ∀ c, equals cmp c xs = equals cmp c ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := h y; simp [equals, Std.ReflCmp.compare_self] at this
  | cons x xs ih =>
    cases ys with
    | nil => have := h x; simp [equals, Std.ReflCmp.compare_self] at this
    | cons y ys =>
      have least : ∀ {a b : T} {as bs : List T}, InOrder cmp (a :: as) →
          equals cmp b (a :: as) = equals cmp b (b :: bs) → (cmp a b).isLE := by
        intro a b as bs ho he
        have hb : b ∈ equals cmp b (a :: as) := by
          rw [he]; simp [equals, Std.ReflCmp.compare_self]
        have hb := (List.mem_filter.1 hb).1
        rcases List.mem_cons.1 hb with rfl | hb
        · simp [Std.ReflCmp.compare_self]
        · exact (List.pairwise_cons.1 ho).1 b hb
      have hxy := least hx (h y)
      have hyx := least hy (h x).symm
      have he : cmp x y = .eq := by
        rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := y) (b := x)] at hyx
        revert hxy hyx; cases cmp x y <;> decide
      have hh := h x
      simp only [equals, List.filter_cons, Std.ReflCmp.compare_self, he, beq_self_eq_true,
        ↓reduceIte, List.cons.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      congr 1
      refine ih (List.pairwise_cons.1 hx).2 (List.pairwise_cons.1 hy).2 fun c => ?_
      have := h c
      simp only [equals, List.filter_cons] at this ⊢
      split at this
      · exact (List.cons.inj this).2
      · exact this

/-- The stable sort of Lean's library is one, so it gives the same list. -/
theorem mergeSort_eq (xs : List T) : xs.mergeSort (fun a b => (cmp a b).isLE) = sorted cmp xs := by
  have trans : ∀ a b c : T, (cmp a b).isLE = true → (cmp b c).isLE = true →
      (cmp a c).isLE = true := fun _ _ _ => Std.TransCmp.isLE_trans
  have total : ∀ a b : T, ((cmp a b).isLE || (cmp b a).isLE) = true := fun a b => by
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]; cases cmp a b <;> rfl
  refine stable_unique cmp (List.pairwise_mergeSort trans total xs) (sortedWith_sorted cmp xs)
    fun c => ?_
  rw [sortedWith_stable]
  have hs : (equals cmp c xs).Sublist (xs.mergeSort fun a b => (cmp a b).isLE) := by
    refine List.sublist_mergeSort trans total ?_ List.filter_sublist
    refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {a b} ha hb _ => ?_)
      (List.pairwise_iff_forall_sublist.2 fun _ => trivial)
    have ha := eq_of_beq (List.mem_filter.1 ha).2
    have hb := eq_of_beq (List.mem_filter.1 hb).2
    rw [← Std.TransCmp.congr_left ha, hb]; rfl
  have hf := hs.filter fun x => cmp c x == .eq
  simp only [equals, List.filter_filter, Bool.and_self] at hf ⊢
  exact (hf.eq_of_length (((List.mergeSort_perm xs _).filter _).length_eq).symm).symm

end

/-- The order of `sorted_by(key)`, and of `sorted_desc_by(key)` when `desc` holds. -/
def byKey [Ord K] (desc : Bool) (key : T → K) (a b : T) : Ordering :=
  if desc then compare (key b) (key a) else compare (key a) (key b)

instance [Ord K] [Std.TransOrd K] (desc : Bool) (key : T → K) :
    Std.TransCmp (byKey desc key) where
  eq_swap {a b} := by
    cases desc
    · exact Std.OrientedOrd.eq_swap (a := key a) (b := key b)
    · exact Std.OrientedOrd.eq_swap (a := key b) (b := key a)
  isLE_trans {a b c} h h' := by
    cases desc
    · exact Std.TransCmp.isLE_trans (cmp := compare) h h'
    · exact Std.TransCmp.isLE_trans (cmp := compare) h' h

/-- `sorted_by(key)` and `sorted_desc_by(key)` give the one list that is in the order of its
keys, ascending or descending, and stable: the list that `sorted_with` gives with a comparison
of the keys (std.list-sorting). -/
theorem sortedBy_eq [Ord K] [Std.TransOrd K] (desc : Bool) (key : T → K) (xs : List T) :
    Id.run (sortedBy desc xs fun x => pure (key x)) = sorted (byKey desc key) xs := by
  have hz : (xs.map key).zip xs = xs.map fun x => (key x, x) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [← mergeSort_eq]
  have hm := List.map_mergeSort (l := xs) (f := fun x => (key x, x))
    (s := fun a b : K × T => (if desc then compare b.1 a.1 else compare a.1 b.1).isLE)
    (r := fun a b => (byKey desc key a b).isLE) (fun _ _ _ _ => rfl)
  simp only [sortedBy, List.mapM_pure, pure_bind, Id.run_pure, hz, ← hm, List.map_map]
  exact List.map_id _

/-- Whatever `compare` answers, `sorted_by` and `sorted_desc_by` give every element of the
receiver exactly once (std.list-sorting). -/
theorem sortedBy_perm [Ord K] (desc : Bool) (key : T → K) (xs : List T) :
    (Id.run (sortedBy desc xs fun x => pure (key x))).Perm xs := by
  have hz : ((xs.map key).zip xs).map Prod.snd = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have := (List.mergeSort_perm ((xs.map key).zip xs) fun a b =>
    (if desc then compare b.1 a.1 else compare a.1 b.1).isLE).map Prod.snd
  rw [hz] at this
  simpa only [sortedBy, List.mapM_pure, pure_bind, Id.run_pure] using this

end Stilt.Library.Lists
