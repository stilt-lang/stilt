import Stilt.Library.Lists.Changes

/-!
# `Heap`

A priority queue is a binary heap in a list (std.heap). `push` and `pop` never panic, whatever
the list holds, and keep the heap's elements. On a heap in order, `pop` gives a smallest
element, and leaves a heap in order.

The loops of `push` and `pop` give, beside the list, how many times they swap, which no
program sees: it is at most the logarithm of the heap's length.
-/

namespace Stilt.Library

open Lists

/-- `Heap<T>`. -/
structure Heap (T : Type) where
  items : List T := []
  deriving DecidableEq, Repr

namespace Heap

variable {T : Type} [Ord T]

/-- The `while` of `push`, from index `i`. -/
def siftUp (items : List T) (i : Int) : Except Panic (List T × Nat) :=
  if _h : i > 0 then
    let parent := (i - 1).tdiv 2
    index items parent >>= fun p =>
    index items i >>= fun x =>
    if (compare p x).isLE then .ok (items, 0)
    else
      swap items i parent >>= fun items =>
      siftUp items parent >>= fun r =>
      .ok (r.1, r.2 + 1)
  else .ok (items, 0)
termination_by i.toNat
decreasing_by rw [half_nonneg (by omega)]; omega

/-- `h.push(x)`, as the heap it leaves and its swaps. -/
def push (h : Heap T) (x : T) : Except Panic (Heap T × Nat) :=
  let items := Lists.push h.items x
  (siftUp items (len items - 1)).map fun r => (⟨r.1⟩, r.2)

/-- `left < items.len() && items[left] < items[smallest]`, then `smallest = left`. -/
def smaller (items : List T) (child smallest : Int) : Except Panic Int :=
  if child < len items then
    index items child >>= fun c =>
    index items smallest >>= fun s =>
    .ok (if compare c s = .lt then child else smallest)
  else .ok smallest

/-- The `loop` of `pop`, from index `i`. The `else` that ends it when `smallest` isn't after `i`
is never taken: `smallest` is `i` or one of its children. -/
def siftDown (items : List T) (i : Int) : Except Panic (List T × Nat) :=
  let left := 2 * i + 1
  let right := left + 1
  smaller items left i >>= fun smallest =>
  smaller items right smallest >>= fun smallest =>
  if smallest = i then .ok (items, 0)
  else
    swap items i smallest >>= fun items' =>
    if _h : i < smallest ∧ smallest < len items ∧ len items' = len items then
      siftDown items' smallest >>= fun r =>
      .ok (r.1, r.2 + 1)
    else .ok (items', 1)
termination_by (len items - i).toNat
decreasing_by omega

/-- `h.pop()`: the element it gives, the heap it leaves, and its swaps. -/
def pop (h : Heap T) : Except Panic (Option T × Heap T × Nat) :=
  match Lists.pop h.items with
  | none => .ok (none, h, 0)
  | some (last, items) =>
    match first items with
    | none => .ok (some last, ⟨items⟩, 0)
    | some top =>
      store items 0 last >>= fun items =>
      siftDown items 0 >>= fun r =>
      .ok (some top, ⟨r.1⟩, r.2)

/-- `Heap.from_list(xs)`. -/
def fromList (xs : List T) : Except Panic (Heap T) :=
  xs.foldlM (fun h x => (push h x).map Prod.fst) {}

def peek (h : Heap T) : Option T := first h.items

/-- `h.to_list()`, which is `items.sorted()`. -/
def toList (h : Heap T) : List T := Id.run (sortedBy false h.items fun x => pure x)

/-! ## Swapping -/

omit [Ord T] in
theorem swap_spec (xs : List T) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    ∃ ys, swap xs i j = .ok ys ∧ ys.length = xs.length ∧ ys.Perm xs ∧
      ∀ k, ys[k]? = if k = j then xs[i]? else if k = i then xs[j]? else xs[k]? := by
  refine ⟨_, swap_ok hi hj, by simp, List.set_set_perm hi hj, fun k => ?_⟩
  by_cases hk : k < xs.length
  · rw [List.getElem?_eq_getElem (by simpa using hk), getElem_swap hi hj hk]
    split
    · rw [List.getElem?_eq_getElem hi]
    · split
      · rw [List.getElem?_eq_getElem hj]
      · rw [List.getElem?_eq_getElem hk]
  · rw [List.getElem?_eq_none (by simpa using hk), ite_eq_right (by omega), ite_eq_right (by omega),
      List.getElem?_eq_none (by omega)]

/-- Of two elements, the first isn't greater. An index out of the list is no element. -/
def Le (a b : Option T) : Prop := ∀ x ∈ a, ∀ y ∈ b, (compare x y).isLE

/-- The order of a binary heap: no element is greater than the two at `2 i + 1` and
`2 i + 2`, whose parent it is. -/
def InOrder (items : List T) : Prop := ∀ j, 0 < j → Le items[(j - 1) / 2]? items[j]?

/-- The order but between `i` and its parent, and `i`'s parent isn't greater than `i`'s
children. -/
structure UpTo (items : List T) (i : Nat) : Prop where
  other : ∀ j, 0 < j → j ≠ i → Le items[(j - 1) / 2]? items[j]?
  above : 0 < i → ∀ j, 0 < j → (j - 1) / 2 = i → Le items[(i - 1) / 2]? items[j]?

/-- The order but between `i` and its children, and `i`'s parent isn't greater than them. -/
structure DownTo (items : List T) (i : Nat) : Prop where
  other : ∀ j, 0 < j → (j - 1) / 2 ≠ i → Le items[(j - 1) / 2]? items[j]?
  above : 0 < i → ∀ j, 0 < j → (j - 1) / 2 = i → Le items[(i - 1) / 2]? items[j]?

/-! ## `push` -/

/-- Whatever the list, the loop of `push` ends without a panic, keeps the elements, and swaps at
most as often as the index halves (std.heap). -/
theorem siftUp_ok (items : List T) {i : Nat} (hi : i < items.length) :
    ∃ r, siftUp items i = .ok r ∧ r.1.Perm items ∧ 2 ^ r.2 ≤ i + 1 := by
  induction i using Nat.strongRecOn generalizing items with
  | _ i ih =>
    rw [siftUp]
    by_cases h0 : i = 0
    · subst h0; exact ⟨(items, 0), by simp, .refl _, by simp⟩
    · have hp : ((i : Int) - 1).tdiv 2 = (((i - 1) / 2 : Nat) : Int) := by
        rw [half_nonneg (by omega)]; omega
      have hpl : (i - 1) / 2 < items.length := by omega
      rw [dite_eq_left (by omega)]
      simp only [hp, index, get_natCast, List.getElem?_eq_getElem hpl,
        List.getElem?_eq_getElem hi, bind, Except.bind]
      split
      · exact ⟨_, rfl, .refl _, by simp⟩
      · obtain ⟨ys, hs, hl, hperm, -⟩ := swap_spec items hi hpl
        obtain ⟨r, hr, hr1, hr2⟩ := ih ((i - 1) / 2) (by omega) ys (by omega)
        rw [hs]
        simp only [hr]
        refine ⟨_, rfl, hr1.trans hperm, ?_⟩
        simp only [Nat.pow_succ]; omega

variable [Std.TransOrd T]

theorem Le.trans {a b c : Option T} (h : Le a b) (h' : Le b c) (hb : b.isSome) : Le a c := by
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hb
  exact fun x hx z hz => Std.TransOrd.isLE_trans (h x hx y rfl) (h' y rfl z hz)

theorem Le.refl (a : Option T) : Le a a := by
  intro x hx y hy
  rw [Option.mem_def] at hx hy
  rw [hx, Option.some.injEq] at hy
  subst hy; simp [Std.ReflOrd.compare_self]

theorem siftUp_order {items : List T} {i : Nat} (hi : i < items.length) (h : UpTo items i)
    {r : List T × Nat} (hr : siftUp items i = .ok r) : InOrder r.1 := by
  induction i using Nat.strongRecOn generalizing items r with
  | _ i ih =>
    rw [siftUp] at hr
    by_cases h0 : i = 0
    · subst h0
      simp only [Int.natCast_zero, gt_iff_lt, Int.lt_irrefl, ↓reduceDIte, Except.ok.injEq] at hr
      subst hr
      exact fun j hj => h.other j hj (by omega)
    · have hp : ((i : Int) - 1).tdiv 2 = (((i - 1) / 2 : Nat) : Int) := by
        rw [half_nonneg (by omega)]; omega
      have hpl : (i - 1) / 2 < items.length := by omega
      rw [dite_eq_left (by omega)] at hr
      simp only [hp, index, get_natCast, List.getElem?_eq_getElem hpl,
        List.getElem?_eq_getElem hi, bind, Except.bind] at hr
      split at hr
      · rename_i hle
        simp only [Except.ok.injEq] at hr
        subst hr
        intro j hj
        by_cases hji : j = i
        · subst hji
          rw [List.getElem?_eq_getElem hpl, List.getElem?_eq_getElem hi]
          rintro x ⟨⟩ y ⟨⟩; exact hle
        · exact h.other j hj hji
      · rename_i hle
        obtain ⟨ys, hs, hl, -, hg⟩ := swap_spec items hi hpl
        obtain ⟨r', hr', -⟩ := siftUp_ok ys (i := (i - 1) / 2) (by rw [hl]; exact hpl)
        show InOrder r.1
        rw [hs] at hr
        simp only [hr', Except.ok.injEq] at hr
        subst hr
        refine ih ((i - 1) / 2) (by omega) (r := r') (by rw [hl]; exact hpl) ?_ hr'
        have hxp : Le items[i]? items[(i - 1) / 2]? := by
          rw [List.getElem?_eq_getElem hpl, List.getElem?_eq_getElem hi]
          rintro x ⟨⟩ y ⟨⟩
          rw [Std.OrientedOrd.eq_swap]
          revert hle; cases compare items[(i - 1) / 2] items[i] <;> simp
        have hps : items[(i - 1) / 2]?.isSome := by simp [hpl]
        have his : items[i]?.isSome := by simp [hi]
        generalize hq : (i - 1) / 2 = p at *
        constructor
        · intro j hj hjp
          rw [hg, hg, ite_eq_right hjp]
          by_cases hji : j = i
          · subst hji; simpa [hq] using hxp
          · rw [ite_eq_right hji]
            by_cases h1 : (j - 1) / 2 = p
            · rw [ite_eq_left h1]
              exact hxp.trans (h1 ▸ h.other j hj hji) hps
            · rw [ite_eq_right h1]
              by_cases h2 : (j - 1) / 2 = i
              · rw [ite_eq_left h2]
                rw [← hq]; exact h.above (by omega) j hj h2
              · rw [ite_eq_right h2]; exact h.other j hj hji
        · intro hp0 j hj hjp
          rw [hg, hg, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hpp := h.other p hp0 (by omega)
          split
          · exact hpp
          · rename_i hji
            exact hpp.trans (hjp ▸ h.other j hj hji) hps

omit [Std.TransOrd T] in
theorem push_ok (h : Heap T) (x : T) :
    ∃ r, push h x = .ok r ∧ r.1.items.Perm (x :: h.items) ∧ 2 ^ r.2 ≤ h.items.length + 1 := by
  have hl : len (Lists.push h.items x) - 1 = (h.items.length : Int) := by
    simp [len, Lists.push]
  obtain ⟨r, hr, h1, h2⟩ := siftUp_ok (Lists.push h.items x) (i := h.items.length)
    (by simp [Lists.push])
  refine ⟨(⟨r.1⟩, r.2), ?_, h1.trans (by simp [Lists.push]), h2⟩
  simp only [push, hl, hr]; rfl

theorem push_order {h : Heap T} (ho : InOrder h.items) {x : T} {r : Heap T × Nat}
    (hr : push h x = .ok r) : InOrder r.1.items := by
  have hl : len (Lists.push h.items x) - 1 = (h.items.length : Int) := by
    simp [len, Lists.push]
  have hlt : h.items.length < (Lists.push h.items x).length := by simp [Lists.push]
  obtain ⟨s, hs, -⟩ := siftUp_ok (Lists.push h.items x) hlt
  simp only [push, hl, hs, Except.map, Except.ok.injEq] at hr
  subst hr
  have old : ∀ {j : Nat}, j ≠ h.items.length → (Lists.push h.items x)[j]? = h.items[j]? := by
    intro j hj
    by_cases hj' : j < h.items.length
    · simp [Lists.push, List.getElem?_append_left hj']
    · have h1 : (Lists.push h.items x)[j]? = none :=
        List.getElem?_eq_none (by
          simp only [Lists.push, List.length_append, List.length_cons, List.length_nil]; omega)
      have h2 : h.items[j]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]
  suffices hu : UpTo (Lists.push h.items x) h.items.length from siftUp_order hlt hu hs
  refine ⟨fun j hj hji => ?_, fun _ j hj hjp => ?_⟩
  · by_cases hj' : j < h.items.length
    · rw [old hji, old (j := (j - 1) / 2) (by omega)]; exact ho j hj
    · have : h.items[j]? = none := List.getElem?_eq_none (by omega)
      rw [old hji, this]; intro x _ y hy; cases hy
  · have : h.items[j]? = none := List.getElem?_eq_none (by omega)
    rw [old (j := j) (by omega), this]
    intro x _ y hy; cases hy

/-! ## `pop` -/

omit [Std.TransOrd T] in
theorem smaller_ok (items : List T) {c i : Nat} (hi : i < items.length) :
    ∃ r : Nat, smaller items c i = .ok (r : Int) ∧ r < items.length ∧ (r = i ∨ r = c) := by
  unfold smaller
  by_cases hc : c < items.length
  · rw [ite_eq_left (by simp only [len]; omega)]
    simp only [index, get_natCast, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hi,
      bind, Except.bind]
    split
    · exact ⟨c, rfl, hc, .inr rfl⟩
    · exact ⟨i, rfl, hi, .inl rfl⟩
  · rw [ite_eq_right (by simp only [len]; omega)]
    exact ⟨i, rfl, hi, .inl rfl⟩

/-- The index that `smaller` gives holds an element that isn't greater than either. -/
theorem smaller_le {items : List T} {c i r : Nat} (hi : i < items.length)
    (h : smaller items c i = .ok (r : Int)) :
    Le items[r]? items[i]? ∧ Le items[r]? items[c]? := by
  unfold smaller at h
  by_cases hc : c < items.length
  · rw [ite_eq_left (by simp only [len]; omega)] at h
    simp only [index, get_natCast, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hi,
      bind, Except.bind, Except.ok.injEq] at h
    rw [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hi]
    split at h
    · rename_i hlt
      obtain rfl : c = r := by omega
      rw [List.getElem?_eq_getElem hc]
      exact ⟨by rintro x ⟨⟩ y ⟨⟩; rw [hlt]; rfl, Le.refl _⟩
    · rename_i hlt
      obtain rfl : i = r := by omega
      rw [List.getElem?_eq_getElem hi]
      refine ⟨Le.refl _, ?_⟩
      rintro x ⟨⟩ y ⟨⟩
      rw [Std.OrientedOrd.eq_swap]
      revert hlt; cases compare items[c] items[i] <;> simp
  · rw [ite_eq_right (by simp only [len]; omega)] at h
    simp only [Except.ok.injEq] at h
    obtain rfl : i = r := by omega
    refine ⟨Le.refl _, ?_⟩
    rw [List.getElem?_eq_none (i := c) (by omega)]
    intro x _ y hy; cases hy

/-- One turn of the loop of `pop`: `s` is `i` or a child of it. -/
theorem siftDown_turn (items : List T) {i : Nat} (hi : i < items.length) :
    ∃ s : Nat, s < items.length ∧ (s = i ∨ s = 2 * i + 1 ∨ s = 2 * i + 2) ∧
      (∀ j, 0 < j → (j - 1) / 2 = i → Le items[s]? items[j]?) ∧ Le items[s]? items[i]? ∧
      siftDown items i = if s = i then .ok (items, 0) else
        swap items i s >>= fun items' =>
          if len items' = len items then siftDown items' s >>= fun r => .ok (r.1, r.2 + 1)
          else .ok (items', 1) := by
  obtain ⟨a, ha, hal, hai⟩ := smaller_ok items (c := 2 * i + 1) hi
  obtain ⟨b, hb, hbl, hbi⟩ := smaller_ok items (c := 2 * i + 2) hal
  have la := smaller_le hi ha
  have lb := smaller_le hal hb
  have has : items[a]?.isSome := by simp [hal]
  refine ⟨b, hbl, by omega, fun j hj hji => ?_, lb.1.trans la.1 has, ?_⟩
  · have : j = 2 * i + 1 ∨ j = 2 * i + 2 := by omega
    rcases this with rfl | rfl
    · exact lb.1.trans la.2 has
    · exact lb.2
  · rw [siftDown]
    rw [show (2 * (i : Int) + 1) = ((2 * i + 1 : Nat) : Int) by omega,
      show ((2 * i + 1 : Nat) : Int) + 1 = ((2 * i + 2 : Nat) : Int) by omega]
    simp only [ha, hb, bind, Except.bind, Int.natCast_inj]
    split
    · rfl
    · have hsw : (i : Int) < b ∧ (b : Int) < len items := by simp only [len]; omega
      cases swap items i b with
      | error p => rfl
      | ok ys => simp only [hsw, true_and, dite_eq_ite]

theorem siftDown_ok (items : List T) {i c : Nat} (hi : i < items.length)
    (hc : items.length < (i + 1) * 2 ^ (c + 1)) :
    ∃ r, siftDown items i = .ok r ∧ r.1.Perm items ∧ r.2 ≤ c ∧
      (DownTo items i → InOrder r.1) := by
  induction c generalizing items i with
  | zero =>
    obtain ⟨s, hs, hsi, hc', -, h⟩ := siftDown_turn items hi
    obtain rfl : s = i := by omega
    rw [ite_eq_left rfl] at h
    refine ⟨_, h, .refl _, by simp, fun ho j hj => ?_⟩
    by_cases hji : (j - 1) / 2 = s
    · rw [hji]; exact hc' j hj hji
    · exact ho.other j hj hji
  | succ c ih =>
    obtain ⟨s, hs, hsi, hc', hle, h⟩ := siftDown_turn items hi
    by_cases hsi' : s = i
    · subst hsi'
      rw [ite_eq_left rfl] at h
      refine ⟨_, h, .refl _, by simp, fun ho j hj => ?_⟩
      by_cases hji : (j - 1) / 2 = s
      · rw [hji]; exact hc' j hj hji
      · exact ho.other j hj hji
    · obtain ⟨ys, hsw, hl, hperm, hg⟩ := swap_spec items hi hs
      have hpow : (i + 1) * 2 ^ (c + 1 + 1) ≤ (s + 1) * 2 ^ (c + 1) := by
        rw [Nat.pow_succ 2 (c + 1), Nat.mul_comm (2 ^ (c + 1)) 2, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨r, hr, h1, h2, h3⟩ := ih ys (i := s) (by omega) (by omega)
      rw [ite_eq_right hsi', hsw] at h
      simp only [bind, Except.bind, len, hl, ↓reduceIte, hr] at h
      refine ⟨_, h, h1.trans hperm, by simp only []; omega, fun ho => h3 ⟨fun j hj hjs => ?_, fun _ j hj hjs => ?_⟩⟩
      · rw [hg, hg, ite_eq_right hjs]
        by_cases hpi : (j - 1) / 2 = i
        · rw [ite_eq_left hpi]
          split
          · exact hle
          · rw [ite_eq_right (by omega)]; exact hc' j hj hpi
        · rw [ite_eq_right hpi, ite_eq_right (by omega)]
          split
          · rename_i hji
            subst hji
            exact ho.above hj s (by omega) (by omega)
          · exact ho.other j hj hpi
      · have hsp : (s - 1) / 2 = i := by omega
        rw [hg, hg, hsp, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          ite_eq_right (by omega), ← hjs]
        exact ho.other j hj (by omega)

/-- The first element of a heap in order is a smallest one. -/
theorem least {items : List T} (h : InOrder items) (j : Nat) : Le items[0]? items[j]? := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases hj : j = 0
    · subst hj; exact Le.refl _
    · by_cases hl : j < items.length
      · exact (ih _ (by omega)).trans (h j (by omega)) (by
          simp [show (j - 1) / 2 < items.length by omega])
      · rw [List.getElem?_eq_none (i := j) (by omega)]
        intro x _ y hy; cases hy

/-- `pop` never panics, and swaps at most `c` times on a heap of fewer than `2 ^ (c + 1)`
elements. It gives `None` exactly when the heap is empty. Otherwise it takes out the element at
index 0, which is a smallest one when the heap is in order, and leaves the others, in order
(std.heap). -/
theorem pop_ok (h : Heap T) {c : Nat} (hc : h.items.length < 2 ^ (c + 1)) :
    ∃ top h' swaps, pop h = .ok (top, h', swaps) ∧ swaps ≤ c ∧ top = h.items[0]? ∧
      (top.toList ++ h'.items).Perm h.items ∧
      (InOrder h.items → InOrder h'.items ∧ ∀ x ∈ top, ∀ y ∈ h.items, (compare x y).isLE) := by
  have small : InOrder h.items → ∀ x ∈ h.items[0]?, ∀ y ∈ h.items, (compare x y).isLE := by
    intro ho x hx y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    exact least ho j x hx _ (List.getElem?_eq_getElem hj)
  obtain ⟨items⟩ := h
  simp only at *
  unfold pop
  cases hp : Lists.pop items with
  | none =>
    obtain rfl := pop_eq_none.1 hp
    exact ⟨none, ⟨[]⟩, 0, rfl, Nat.zero_le _, rfl, .refl _, fun ho => ⟨ho, small ho⟩⟩
  | some p =>
    obtain ⟨last, rest⟩ := p
    obtain rfl := pop_eq_some.1 hp
    cases rest with
    | nil =>
      exact ⟨some last, ⟨[]⟩, 0, rfl, Nat.zero_le _, rfl, .refl _,
        fun ho => ⟨fun j hj x hx => by simp at hx, small ho⟩⟩
    | cons top rest =>
      have hst : store (top :: rest) 0 last = .ok (last :: rest) := by
        simp [store, len]
      have hl : (last :: rest).length < (0 + 1) * 2 ^ (c + 1) := by
        simp only [Lists.push, List.length_append, List.length_cons] at hc ⊢; omega
      obtain ⟨r, hr, h1, h2, h3⟩ := siftDown_ok (last :: rest) (i := 0) (by simp) hl
      refine ⟨some top, ⟨r.1⟩, r.2, ?_, h2, by simp [Lists.push], ?_, fun ho => ⟨h3 ?_, small ho⟩⟩
      · simp only [first_eq, List.head?_cons, hst, bind, Except.bind]
        simp only [Int.natCast_zero] at hr
        rw [hr]
      · refine (List.Perm.cons top h1).trans ?_
        exact .cons _ (List.perm_append_comm (l₁ := [last]))
      · refine ⟨fun j hj hji => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
        by_cases hjl : j < (last :: rest).length
        · have e : ∀ {k : Nat}, 0 < k → k < (last :: rest).length →
              (last :: rest)[k]? = (Lists.push (top :: rest) last)[k]? := by
            intro k hk hkl
            obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
            simp only [List.length_cons] at hkl
            simp [Lists.push, List.getElem?_append_left (show k < rest.length by omega)]
          rw [e (by omega) (by omega), e hj hjl]
          exact ho j hj
        · rw [List.getElem?_eq_none (i := j) (by omega)]
          intro x _ y hy; cases hy

/-! ## `from_list` and `to_list` -/

/-- `Heap.from_list(xs)` never panics, and gives a heap in order of the elements of `xs`
(std.heap). -/
theorem fromList_ok (xs : List T) :
    ∃ h, fromList xs = .ok h ∧ h.items.Perm xs ∧ InOrder h.items := by
  suffices ∀ (xs : List T) (h : Heap T), InOrder h.items →
      ∃ h', xs.foldlM (fun h x => (push h x).map Prod.fst) h = Except.ok h' ∧
        h'.items.Perm (h.items ++ xs) ∧ InOrder h'.items from by
    simpa [fromList] using this xs {} (fun j _ x hx => by simp at hx)
  intro xs
  induction xs with
  | nil => intro h ho; exact ⟨h, rfl, by simp, ho⟩
  | cons x xs ih =>
    intro h ho
    obtain ⟨r, hr, h1, -⟩ := push_ok h x
    obtain ⟨h', hh, h2, h3⟩ := ih r.1 (push_order ho hr)
    refine ⟨h', by rw [List.foldlM_cons, hr]; exact hh, h2.trans ?_, h3⟩
    exact (h1.append_right xs).trans List.perm_middle.symm

/-- `to_list()` gives the elements in ascending order (std.heap).

Missing from std.heap: what its functions cost, and its impls of `Ord` and `Show`. -/
theorem toList_spec (h : Heap T) :
    (toList h).Perm h.items ∧ (toList h).Pairwise fun a b => (compare a b).isLE :=
  ⟨sortedBy_perm false _ h.items, by
    have := sortedWith_sorted (byKey false fun x : T => x) h.items
    rw [← sortedBy_eq] at this
    exact this⟩

end Heap

end Stilt.Library
