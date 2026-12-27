/-!
# Sorting by a key

Several lists of the Reference are written in the order of a path: the lines of a content
hash (packages.content-hash), those of a `docs.lock` (docs.lock-file) and the files that
`stilt test` runs (program.test-order). Each is one function of what it lists, whatever the
order in which a file system gives it: that is this file's lemma, for a key that no two
entries share.
-/

namespace Stilt.Names

/-- With one entry for a key, a list has one entry with it. -/
theorem same_key {α β : Type} {key : α → β} {l : List α} (h : (l.map key).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (e : key x = key y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
      rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
      · exact ex.trans ey.symm
      · exact absurd (by rw [← e, ex]) (h.1 y hy')
      · exact absurd (by rw [e, ey]) (h.1 x hx')
      · exact ih h.2 hx' hy'

/-- Sorting by a key that no two entries share gives one list, whatever the order of the
entries before it. -/
theorem sort_order {α β : Type} {key : α → β} {le : β → β → Bool}
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (antisymm : ∀ x y, le x y = true → le y x = true → x = y)
    {a b : List α} (h : (a.map key).Nodup) (hp : a.Perm b) :
    a.mergeSort (fun x y => le (key x) (key y)) =
      b.mergeSort (fun x y => le (key x) (key y)) := by
  have ht : ∀ x y : α, (le (key x) (key y) || le (key y) (key x)) = true :=
    fun x y => total _ _
  have htr : ∀ x y z : α, le (key x) (key y) = true → le (key y) (key z) = true →
      le (key x) (key z) = true := fun x y z => trans _ _ _
  refine List.Perm.eq_of_pairwise (le := fun x y => le (key x) (key y) = true) ?_
    (List.pairwise_mergeSort htr ht a) (List.pairwise_mergeSort htr ht b)
    ((List.mergeSort_perm a _).trans (hp.trans (List.mergeSort_perm b _).symm))
  intro x y hx hy hxy hyx
  exact same_key h ((List.mergeSort_perm a _).mem_iff.mp hx)
    (hp.mem_iff.mpr ((List.mergeSort_perm b _).mem_iff.mp hy)) (antisymm _ _ hxy hyx)

end Stilt.Names
