import Stilt.Library.Random

/-!
# Shuffling

`shuffle` draws an index `j` from 0 to `i` for each index `i` from the last down to 1, and
swaps the two elements (std.shuffling). `arrange` is what it does with the indexes it draws.
Each order of the elements is what `arrange` gives for some indexes, and, when the elements
differ, for only one choice of them. So the orders are equally likely when the draws are.

A generator has 2^64 states, fewer than the orders of 21 elements, so no seed gives some of
the orders of a longer list.
-/

namespace Stilt.Library.Random

open Lists

variable {T : Type}

/-- The `while` of `shuffle`. -/
def shuffleFrom (xs : List T) (i : Int) (s : Rng) : Except Panic (List T × Rng) :=
  if _h : i > 0 then
    below (i + 1) s >>= fun r =>
    swap xs i r.1 >>= fun xs =>
    shuffleFrom xs (i - 1) r.2
  else .ok (xs, s)
termination_by i.toNat
decreasing_by omega

/-- `rng.shuffle(inout xs)`, as the list and the generator it leaves. `rng.shuffled(xs)` shuffles a
copy of `xs` and gives it, so these are its result and the generator it leaves too
(std.shuffling). -/
def shuffle (xs : List T) (s : Rng) : Except Panic (List T × Rng) := shuffleFrom xs (len xs - 1) s

/-- `rng.pick(xs)`. -/
def pick (xs : List T) (s : Rng) : Except Panic (Option T × Rng) :=
  if xs.isEmpty then .ok (none, s)
  else (below (len xs) s).map fun r => (get xs r.1, r.2)

/-- The list with elements `i` and `j` swapped. -/
def swapped (xs : List T) (i j : Nat) : List T :=
  match xs[i]?, xs[j]? with
  | some x, some y => (xs.set i y).set j x
  | _, _ => xs

/-- The swaps of `shuffle` from index `i` down, for the indexes `js` that it draws. -/
def arrange : List T → Nat → List Nat → List T
  | xs, i + 1, j :: js => arrange (swapped xs (i + 1) j) i js
  | xs, _, _ => xs

/-- Indexes that `shuffle` can draw: one from 0 to `i` for each `i` down to 1. -/
def Drawable : Nat → List Nat → Prop
  | 0, js => js = []
  | i + 1, js => ∃ j js', js = j :: js' ∧ j ≤ i + 1 ∧ Drawable i js'

theorem swapped_spec {xs : List T} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    swapped xs i j = (xs.set i xs[j]).set j xs[i] := by
  simp [swapped, hi, hj]

theorem swapped_perm (xs : List T) (i j : Nat) : (swapped xs i j).Perm xs := by
  by_cases h : i < xs.length ∧ j < xs.length
  · rw [swapped_spec h.1 h.2]; exact List.set_set_perm h.1 h.2
  · unfold swapped
    split
    · rename_i h1 h2
      exact absurd ⟨(List.getElem?_eq_some_iff.1 h1).1, (List.getElem?_eq_some_iff.1 h2).1⟩ h
    · exact .refl _

theorem getElem?_swapped {xs : List T} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (k : Nat) : (swapped xs i j)[k]? = if k = j then xs[i]? else if k = i then xs[j]? else xs[k]? := by
  obtain ⟨ys, hs, -, -, h⟩ : ∃ ys, swap xs i j = .ok ys ∧ True ∧ True ∧
      ∀ k, ys[k]? = if k = j then xs[i]? else if k = i then xs[j]? else xs[k]? := by
    refine ⟨_, swap_ok hi hj, trivial, trivial, fun k => ?_⟩
    by_cases hk : k < xs.length
    · rw [List.getElem?_eq_getElem (by simpa using hk), getElem_swap hi hj hk]
      split
      · rw [List.getElem?_eq_getElem hi]
      · split
        · rw [List.getElem?_eq_getElem hj]
        · rw [List.getElem?_eq_getElem hk]
    · rw [List.getElem?_eq_none (by simpa using hk), ite_eq_right (by omega),
        ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
  rw [swap_ok hi hj] at hs
  cases hs
  rw [swapped_spec hi hj]; exact h k

/-- `shuffle` never panics, and does what `arrange` does with indexes that it can draw
(std.shuffling). -/
theorem shuffle_arrange (xs : List T) (hx : Fits xs) (s : Rng) :
    ∃ js s', Drawable (xs.length - 1) js ∧
      shuffle xs s = .ok (arrange xs (xs.length - 1) js, s') := by
  suffices h : ∀ (i : Nat) (xs : List T) (s : Rng), Fits xs → (i < xs.length ∨ i = 0) →
      ∃ js s', Drawable i js ∧ shuffleFrom xs i s = .ok (arrange xs i js, s') by
    cases xs with
    | nil =>
      refine ⟨[], s, rfl, ?_⟩
      simp only [shuffle]; rw [shuffleFrom, dite_eq_right (by simp [len])]; rfl
    | cons x xs =>
      have := h xs.length (x :: xs) s hx (.inl (by simp))
      simpa [shuffle, len] using this
  intro i
  induction i with
  | zero =>
    intro xs s _ _
    refine ⟨[], s, rfl, ?_⟩
    rw [shuffleFrom, dite_eq_right (by simp)]
    cases xs <;> rfl
  | succ i ih =>
    intro xs s hf hi
    have hi : i + 1 < xs.length := by omega
    have hn : IntTy.i64.Contains (((i + 1 : Nat) : Int) + 1) :=
      index_fits hf (by omega) (by simp only [len]; omega)
    obtain ⟨hp, hv⟩ := below_spec hn s
    rw [shuffleFrom, dite_eq_left (by omega)]
    cases hb : below (((i + 1 : Nat) : Int) + 1) s with
    | error p => have := ((hp p).1 hb).1; omega
    | ok r =>
      obtain ⟨h0, h1⟩ := hv r hb
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0
      have hjl : j < xs.length := by omega
      have hf' : Fits (swapped xs (i + 1) j) := by
        simpa [Fits, len, (swapped_perm xs (i + 1) j).length_eq] using hf
      obtain ⟨js, s', hd, hs⟩ := ih (swapped xs (i + 1) j) r.2 hf'
        (.inl (by rw [(swapped_perm _ _ _).length_eq]; omega))
      refine ⟨j :: js, s', ⟨j, js, rfl, by omega, hd⟩, ?_⟩
      simp only [bind, Except.bind, hj]
      have hsw := swap_ok (xs := xs) hi hjl
      rw [← swapped_spec hi hjl] at hsw
      rw [hsw]
      simp only []
      rw [show ((i + 1 : Nat) : Int) - 1 = (i : Int) by omega, hs]; rfl

/-- `shuffle` puts the elements in some order: none is lost, and none is new (std.shuffling). -/
theorem arrange_perm (xs : List T) (i : Nat) (js : List Nat) : (arrange xs i js).Perm xs := by
  induction i generalizing xs js with
  | zero => cases js <;> exact .refl _
  | succ i ih =>
    cases js with
    | nil => exact .refl _
    | cons j js => exact (ih _ _).trans (swapped_perm _ _ _)

theorem getElem?_arrange {xs : List T} {i k : Nat} (js : List Nat) (hk : i < k)
    (hd : Drawable i js) (hi : i < xs.length) : (arrange xs i js)[k]? = xs[k]? := by
  induction i generalizing xs js with
  | zero => cases js <;> rfl
  | succ i ih =>
    obtain ⟨j, js', rfl, hj, hd⟩ := hd
    have hl := (swapped_perm xs (i + 1) j).length_eq
    rw [arrange, ih js' (by omega) hd (by omega), getElem?_swapped hi (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Every order of the elements is one that `shuffle` can give (std.shuffling). -/
theorem arrange_onto {xs ys : List T} (h : ys.Perm xs) :
    ∃ js, Drawable (xs.length - 1) js ∧ arrange xs (xs.length - 1) js = ys := by
  suffices ∀ (i : Nat) (xs : List T), i < xs.length → ys.Perm xs →
      (∀ k, i < k → ys[k]? = xs[k]?) → ∃ js, Drawable i js ∧ arrange xs i js = ys by
    cases xs with
    | nil => exact ⟨[], rfl, by simpa [arrange] using h.eq_nil.symm⟩
    | cons x xs =>
      refine this _ _ (by simp) h fun k hk => ?_
      have hl := h.length_eq
      simp only [List.length_cons, Nat.add_sub_cancel] at hk hl
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  intro i
  induction i with
  | zero =>
    intro xs hi hp hk
    refine ⟨[], rfl, ?_⟩
    have hl := hp.length_eq
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have ht : ys = xs := by
          apply List.ext_getElem?
          intro k
          simpa using hk (k + 1) (by omega)
        subst ht
        have : [y].Perm [x] := (List.perm_append_right_iff ys (l₁ := [y]) (l₂ := [x])).1 hp
        have := List.perm_singleton.1 this
        cases this; rfl
  | succ i ih =>
    intro xs hi hp hk
    have hl := hp.length_eq
    have hdrop : ys.drop (i + 2) = xs.drop (i + 2) := by
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_drop, List.getElem?_drop]; exact hk _ (by omega)
    have htake : (ys.take (i + 2)).Perm (xs.take (i + 2)) := by
      rw [← List.take_append_drop (i + 2) ys, ← List.take_append_drop (i + 2) xs, hdrop] at hp
      exact (List.perm_append_right_iff _).1 hp
    have hy : ys[i + 1]'(by omega) ∈ xs.take (i + 2) := by
      refine htake.subset (List.mem_iff_getElem.2 ⟨i + 1, by simp; omega, ?_⟩)
      rw [List.getElem_take]
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hy
    rw [List.length_take] at hj
    rw [List.getElem_take] at he
    have hjl : j < xs.length := by omega
    obtain ⟨js, hd, hs⟩ := ih (swapped xs (i + 1) j)
      (by rw [(swapped_perm _ _ _).length_eq]; omega) (hp.trans (swapped_perm _ _ _).symm)
      (fun k hik => by
        rw [getElem?_swapped hi hjl]
        by_cases hkj : k = j
        · have : j = i + 1 := by omega
          subst this
          rw [ite_eq_left hkj, hkj, List.getElem?_eq_getElem (by omega : i + 1 < ys.length),
            List.getElem?_eq_getElem hi, he]
        · rw [ite_eq_right hkj]
          by_cases hki : k = i + 1
          · rw [ite_eq_left hki, hki, List.getElem?_eq_getElem (by omega : i + 1 < ys.length),
              List.getElem?_eq_getElem hjl, he]
          · rw [ite_eq_right hki]; exact hk k (by omega))
    exact ⟨j :: js, ⟨j, js, rfl, by omega, hd⟩, hs⟩

/-- When the elements differ, two choices of indexes give two orders, so each order comes from
exactly one (std.shuffling). -/
theorem arrange_inj {xs : List T} (hn : xs.Nodup) {i : Nat} (hi : i < xs.length)
    {js js' : List Nat} (hd : Drawable i js) (hd' : Drawable i js')
    (h : arrange xs i js = arrange xs i js') : js = js' := by
  induction i generalizing xs js js' with
  | zero => rw [hd, hd']
  | succ i ih =>
    obtain ⟨j, ks, rfl, hj, hd⟩ := hd
    obtain ⟨j', ks', rfl, hj', hd'⟩ := hd'
    have hl : ∀ j, (swapped xs (i + 1) j).length = xs.length := fun j =>
      (swapped_perm xs (i + 1) j).length_eq
    simp only [arrange] at h
    have top : ∀ {j : Nat}, j ≤ i + 1 → (swapped xs (i + 1) j)[i + 1]? = xs[j]? := by
      intro j hj
      rw [getElem?_swapped hi (by omega)]
      split
      · rename_i he; rw [he]
      · rw [ite_eq_left rfl]
    have e1 := getElem?_arrange (xs := swapped xs (i + 1) j) ks (Nat.lt_succ_self i) hd
      (by rw [hl]; omega)
    have e2 := getElem?_arrange (xs := swapped xs (i + 1) j') ks' (Nat.lt_succ_self i) hd'
      (by rw [hl]; omega)
    have h1 : xs[j]? = xs[j']? := by rw [← top hj, ← top hj', ← e1, ← e2, h]
    obtain rfl : j = j' := (List.Nodup.getElem?_inj (by omega) hn).1 h1
    rw [ih ((swapped_perm _ _ _).nodup_iff.2 hn) (by rw [hl]; omega) hd hd' h]

/-- `pick` gives an element of the list, or `None` for an empty one, which draws nothing. It
never panics (std.shuffling). -/
theorem pick_spec (xs : List T) (hx : Fits xs) (s : Rng) :
    (xs = [] → pick xs s = .ok (none, s)) ∧
      (xs ≠ [] → ∃ x ∈ xs, ∃ s', pick xs s = .ok (some x, s')) := by
  refine ⟨fun h => by subst h; rfl, fun h => ?_⟩
  have hl := List.length_pos_iff.2 h
  obtain ⟨hp, hv⟩ := below_spec hx s
  have he : xs.isEmpty = false := by simpa using h
  simp only [pick, he, Bool.false_eq_true, ↓reduceIte]
  cases hb : below (len xs) s with
  | error p => have := ((hp p).1 hb).1; simp only [len] at this; omega
  | ok r =>
    have hr := hv r hb
    exact ⟨_, List.getElem_mem (n := r.1.toNat) (by simp only [len] at hr; omega), r.2, by
      simp only [Except.map, get_eq_some hr]⟩

end Stilt.Library.Random
