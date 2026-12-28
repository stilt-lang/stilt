import Stilt.Library.Lists.Values
import Stilt.Library.Lists.Slices

/-!
# Searching a list

What `min_by`, `max_by`, `partition_point`, `binary_search`, `is_sorted` and the functions
that compare elements with `eq` give (std.list-searching).
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] {T K : Type}

/-! ## The first smallest and the first largest -/

/-- `x` is the first element of `xs` that every other one stays behind: those before it don't
stay before it, and it stays before those after it. -/
def FirstBest (stay : T → T → Bool) (xs : List T) (x : T) : Prop :=
  ∃ pre post, xs = pre ++ x :: post ∧ (∀ y ∈ pre, stay y x = false) ∧ ∀ y ∈ post, stay x y = true

/-- One turn of `min_by` and `max_by`: the best so far stays, or the element replaces it. -/
def better (stay : K → K → Bool) (best : Option (K × T)) (p : K × T) : Option (K × T) :=
  match best with
  | some b => if stay b.1 p.1 then some b else some p
  | none => some p

theorem foldl_better {stay : K → K → Bool}
    (trans : ∀ a b c, stay a b = true → stay b c = true → stay a c = true)
    (total : ∀ a b, stay a b = false → stay b a = true) (ps : List (K × T)) :
    match ps.foldl (better stay) none with
    | none => ps = []
    | some b => FirstBest (fun a b => stay a.1 b.1) ps b := by
  suffices h : ∀ (ps seen : List (K × T)) (b : K × T),
      FirstBest (fun a b => stay a.1 b.1) seen b →
      ∃ b', ps.foldl (better stay) (some b) = some b' ∧
        FirstBest (fun a b => stay a.1 b.1) (seen ++ ps) b' by
    cases ps with
    | nil => rfl
    | cons p ps =>
      obtain ⟨b', h, hb⟩ := h ps [p] p ⟨[], [], rfl, by simp, by simp⟩
      simp only [List.foldl_cons, better, h]
      exact hb
  intro ps
  induction ps with
  | nil => intro seen b h; exact ⟨b, rfl, by simpa using h⟩
  | cons p ps ih =>
    intro seen b h
    have next : FirstBest (fun a b => stay a.1 b.1) (seen ++ [p])
        (if stay b.1 p.1 then b else p) := by
      obtain ⟨pre, post, rfl, h1, h2⟩ := h
      split
      · rename_i hs
        exact ⟨pre, post ++ [p], by simp, h1, by simpa [or_imp, forall_and] using ⟨fun a b h => h2 (a, b) h, hs⟩⟩
      · rename_i hs
        have hs : stay b.1 p.1 = false := by simpa using hs
        refine ⟨pre ++ b :: post, [], rfl, fun y hy => ?_, by simp⟩
        rw [Bool.eq_false_iff]
        intro hy'
        have hb : stay b.1 y.1 = true := by
          rcases List.mem_append.1 hy with hy | hy
          · exact total _ _ (h1 y hy)
          · rcases List.mem_cons.1 hy with rfl | hy
            · cases hc : stay y.1 y.1
              · exact hc ▸ total _ _ hc
              · rfl
            · exact h2 y hy
        rw [trans _ _ _ hb hy'] at hs
        cases hs
    obtain ⟨b', h', hb⟩ := ih (seen ++ [p]) _ next
    refine ⟨b', ?_, by simpa using hb⟩
    rw [List.foldl_cons, ← h']
    simp only [better]
    split <;> rfl

section
variable [LawfulMonad m] [Ord K]

/-- `min_by` calls `key` once on each element, in order. -/
theorem minBy_calls (xs : List T) (key : T → m K) :
    minBy xs key = (fun ks => ((ks.zip xs).foldl (better fun a b => (compare a b).isLE) none).map
      Prod.snd) <$> xs.mapM key := by
  dsimp only [minBy]
  rw [forIn_calls key (fun s k x => better (fun a b => (compare a b).isLE) s (k, x)) (by
    intro x s; simp only [map_eq_pure_bind]
    refine bind_congr fun k => ?_
    cases s <;> rfl)]
  simp

theorem maxBy_calls (xs : List T) (key : T → m K) :
    maxBy xs key = (fun ks => ((ks.zip xs).foldl (better fun a b => (compare a b).isGE) none).map
      Prod.snd) <$> xs.mapM key := by
  dsimp only [maxBy]
  rw [forIn_calls key (fun s k x => better (fun a b => (compare a b).isGE) s (k, x)) (by
    intro x s; simp only [map_eq_pure_bind]
    refine bind_congr fun k => ?_
    cases s <;> rfl)]
  simp

omit [Ord K] in
theorem zip_map_self (key : T → K) (xs : List T) :
    (xs.map key).zip xs = xs.map fun x => (key x, x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

omit [Ord K] in
theorem FirstBest.of_map {key : T → K} {stay : K → K → Bool} {xs : List T} {b : K × T}
    (h : FirstBest (fun a b : K × T => stay a.1 b.1) (xs.map fun x => (key x, x)) b) :
    FirstBest (fun x y => stay (key x) (key y)) xs b.2 := by
  obtain ⟨pre, post, he, h1, h2⟩ := h
  obtain ⟨pre', rest, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 he
  obtain ⟨x, post', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
  exact ⟨pre', post', rfl, fun y hy => h1 _ (List.mem_map_of_mem hy),
    fun y hy => h2 _ (List.mem_map_of_mem hy)⟩

variable [Std.TransOrd K]

/-- `min_by(key)` gives `None` for an empty list, and otherwise the first element with the
smallest key: every key before its own is greater, and none after it is smaller
(std.list-searching). -/
theorem minBy_first (key : T → K) (xs : List T) :
    match Id.run (minBy xs fun x => pure (key x)) with
    | none => xs = []
    | some x => FirstBest (fun x y => (compare (key x) (key y)).isLE) xs x := by
  have := foldl_better (stay := fun a b : K => (compare a b).isLE)
    (fun _ _ _ => Std.TransOrd.isLE_trans)
    (fun a b h => by
      rw [Std.OrientedOrd.eq_swap (a := b) (b := a)]
      revert h; cases compare a b <;> decide) (xs.map fun x => (key x, x))
  rw [minBy_calls]
  simp only [List.mapM_pure, map_pure, Id.run_pure, zip_map_self]
  revert this
  cases List.foldl _ none (xs.map fun x => (key x, x)) with
  | none => intro h; simpa using h
  | some b => exact FirstBest.of_map (stay := fun a b => (compare a b).isLE)

/-- `max_by(key)` gives `None` for an empty list, and otherwise the first element with the
largest key (std.list-searching). -/
theorem maxBy_first (key : T → K) (xs : List T) :
    match Id.run (maxBy xs fun x => pure (key x)) with
    | none => xs = []
    | some x => FirstBest (fun x y => (compare (key x) (key y)).isGE) xs x := by
  have := foldl_better (stay := fun a b : K => (compare a b).isGE)
    (fun _ _ _ => Std.TransOrd.isGE_trans)
    (fun a b h => by
      rw [Std.OrientedOrd.eq_swap (a := b) (b := a)]
      revert h; cases compare a b <;> decide) (xs.map fun x => (key x, x))
  rw [maxBy_calls]
  simp only [List.mapM_pure, map_pure, Id.run_pure, zip_map_self]
  revert this
  cases List.foldl _ none (xs.map fun x => (key x, x)) with
  | none => intro h; simpa using h
  | some b => exact FirstBest.of_map (stay := fun a b => (compare a b).isGE)

end

/-! ## Binary search -/

/-- The `while` of `partition_point`. -/
def partitionLoop (xs : List T) (p : T → m Bool) (lo hi : Int) : m Int :=
  if _h : lo < hi then
    let mid := lo + (hi - lo).tdiv 2
    match get xs mid with
    | none => pure lo
    | some x => do
      if ← p x then partitionLoop xs p (mid + 1) hi else partitionLoop xs p lo mid
  else pure lo
termination_by (hi - lo).toNat
decreasing_by all_goals (rw [half_nonneg (by omega)]; omega)

/-- `xs.partition_point(p)`. -/
def partitionPoint (xs : List T) (p : T → m Bool) : m Int := partitionLoop xs p 0 (len xs)

theorem partitionLoop_calls (xs : List T) (p : T → Bool) (c lo n : Nat) (hn : n < 2 ^ c)
    (hx : lo + n ≤ xs.length) (log : List T)
    (h1 : ∀ i, i + 1 = lo → ∃ h : i < xs.length, p xs[i] = true)
    (h2 : ∀ h : lo + n < xs.length, p xs[lo + n] = false) :
    ∃ (r : Nat) (visits : List T),
      (partitionLoop xs (logged p) lo ((lo + n : Nat) : Int)).run log = ((r : Int), log ++ visits) ∧
      visits.length ≤ c ∧ r ≤ xs.length ∧
      (∀ i, i + 1 = r → ∃ h : i < xs.length, p xs[i] = true) ∧
      ∀ h : r < xs.length, p xs[r] = false := by
  induction c generalizing lo n log with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    refine ⟨lo, [], ?_, by simp, by omega, h1, by simpa using h2⟩
    rw [partitionLoop, dite_eq_right (by omega)]
    simp; rfl
  | succ c ih =>
    by_cases h0 : n = 0
    · subst h0
      refine ⟨lo, [], ?_, by simp, by omega, h1, by simpa using h2⟩
      rw [partitionLoop, dite_eq_right (by omega)]
      simp; rfl
    · have hmid : (lo : Int) + (((lo + n : Nat) : Int) - lo).tdiv 2 = ((lo + n / 2 : Nat) : Int) := by
        rw [show ((lo + n : Nat) : Int) - lo = (n : Int) by omega, half_natCast]; rfl
      have hm : lo + n / 2 < xs.length := by omega
      rw [Nat.pow_succ] at hn
      rw [partitionLoop, dite_eq_left (by omega)]
      simp only [hmid, get_natCast, List.getElem?_eq_getElem hm]
      cases hp : p xs[lo + n / 2] with
      | true =>
        obtain ⟨r, visits, hr, hv, h⟩ := ih (lo + n / 2 + 1) (n - n / 2 - 1) (by omega) (by omega)
          (log ++ [xs[lo + n / 2]]) (fun i hi => by
            obtain rfl : i = lo + n / 2 := by omega
            exact ⟨hm, hp⟩)
          (fun h => by
            have he : lo + n / 2 + 1 + (n - n / 2 - 1) = lo + n := by omega
            simp only [he] at h ⊢; exact h2 h)
        refine ⟨r, xs[lo + n / 2] :: visits, ?_, by simp only [List.length_cons]; omega, h⟩
        have he : lo + n / 2 + 1 + (n - n / 2 - 1) = lo + n := by omega
        rw [he] at hr
        simp only [StateT.run_bind, logged, StateT.run_modify, StateT.run_pure, pure_bind, hp,
          ↓reduceIte]
        rw [show ((lo + n / 2 : Nat) : Int) + 1 = ((lo + n / 2 + 1 : Nat) : Int) by omega]
        simpa using hr
      | false =>
        obtain ⟨r, visits, hr, hv, h⟩ := ih lo (n / 2) (by omega) (by omega)
          (log ++ [xs[lo + n / 2]]) h1 (fun _ => hp)
        refine ⟨r, xs[lo + n / 2] :: visits, ?_, by simp only [List.length_cons]; omega, h⟩
        simp only [StateT.run_bind, logged, StateT.run_modify, StateT.run_pure, pure_bind, hp,
          Bool.false_eq_true, ↓reduceIte]
        simpa using hr

/-- Whatever `p` answers, `partition_point(p)` ends on a boundary, an index of the list or its
length, with `p` true of the element before it and false of the element at it. It calls `p` at
most `c` times on a list of fewer than `2 ^ c` elements (std.list-searching). -/
theorem partitionPoint_boundary (xs : List T) (p : T → Bool) {c : Nat} (hc : xs.length < 2 ^ c) :
    ∃ (r : Nat) (visits : List T),
      (partitionPoint xs (logged p)).run [] = ((r : Int), visits) ∧
      visits.length ≤ c ∧ r ≤ xs.length ∧
      (∀ i, i + 1 = r → ∃ h : i < xs.length, p xs[i] = true) ∧
      ∀ h : r < xs.length, p xs[r] = false := by
  have := partitionLoop_calls xs p c 0 xs.length hc (by omega) [] (by simp) (by simp)
  simpa [partitionPoint, len] using this

/-- A callback that records its calls gives what the callback gives. -/
theorem partitionPoint_logged (xs : List T) (p : T → Bool) :
    ((partitionPoint xs (logged p)).run []).1 = Id.run (partitionPoint xs fun x => pure (p x)) := by
  have h : ∀ (n : Nat) (lo hi : Int) (log : List T), (hi - lo).toNat = n →
      ((partitionLoop xs (logged p) lo hi).run log).1 =
        Id.run (partitionLoop xs (fun x => pure (p x)) lo hi) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro lo hi log hn
      rw [partitionLoop, partitionLoop]
      by_cases h : lo < hi
      · have := half_nonneg (n := hi - lo) (by omega)
        simp only [h, ↓reduceDIte]
        cases hg : get xs (lo + (hi - lo).tdiv 2) with
        | none => rfl
        | some x =>
          cases hp : p x
          · have := ih _ (by omega) lo (lo + (hi - lo).tdiv 2) (log ++ [x]) rfl
            simpa [logged, hp] using this
          · have := ih _ (by omega) (lo + (hi - lo).tdiv 2 + 1) hi (log ++ [x]) rfl
            simpa [logged, hp] using this
      · simp only [h, ↓reduceDIte]; rfl
  exact h _ _ _ _ rfl

/-- For a list whose elements that satisfy `p` all come before those that don't,
`partition_point(p)` gives the index of the first that doesn't, or the length
(std.list-searching). -/
theorem partitionPoint_eq {xs : List T} {p : T → Bool}
    (h : xs.Pairwise fun a b => p b = true → p a = true) :
    Id.run (partitionPoint xs fun x => pure (p x)) = ((xs.takeWhile p).length : Int) := by
  obtain ⟨r, visits, hr, -, hl, h1, h2⟩ :=
    partitionPoint_boundary xs p (c := xs.length) Nat.lt_two_pow_self
  rw [← partitionPoint_logged, hr]
  simp only [Int.natCast_inj]
  rw [List.pairwise_iff_getElem] at h
  have before : ∀ i (hi : i < r), p (xs[i]'(by omega)) = true := by
    intro i hi
    obtain ⟨hj, hp⟩ := h1 (r - 1) (by omega)
    by_cases he : i = r - 1
    · subst he; exact hp
    · exact h i (r - 1) (by omega) hj (by omega) hp
  have ht : xs.takeWhile p = xs.take r := by
    conv => lhs; rw [← List.take_append_drop r xs]
    rw [List.takeWhile_append_of_pos]
    · by_cases hr : r < xs.length
      · rw [List.drop_eq_getElem_cons hr, List.takeWhile_cons_of_neg (by simp [h2 hr])]; simp
      · rw [List.drop_eq_nil_of_le (by omega)]; simp
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.getElem_take]
      exact before i (by simp only [List.length_take] at hi; omega)
  rw [ht, List.length_take]; omega

section
variable [Ord T]

/-- `xs.binary_search(x)`. -/
def binarySearch (xs : List T) (x : T) : Option Int :=
  let i := Id.run (partitionPoint xs fun y => pure (compare y x == .lt))
  match get xs i with
  | some y => if compare y x = .eq then some i else none
  | none => none

/-- In a sorted list, `binary_search(x)` gives the index of the first element for which
`compare` with `x` gives `Equal`, or `None` when there is none (std.list-searching). -/
theorem binarySearch_eq [Std.TransOrd T] {xs : List T}
    (h : xs.Pairwise fun a b => (compare a b).isLE) (x : T) :
    binarySearch xs x = (xs.findIdx? fun y => compare y x == .eq).map Int.ofNat := by
  have hp : xs.Pairwise fun a b => (compare b x == .lt) = true → (compare a x == .lt) = true :=
    h.imp fun hab hb => by
      have hb := eq_of_beq hb
      rw [Std.TransCmp.lt_of_isLE_of_lt hab hb]; rfl
  unfold binarySearch
  rw [partitionPoint_eq hp]
  simp only [get_natCast]
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.pairwise_cons] at h hp
    have ih := ih h.2 hp.2
    cases hy : compare y x with
    | lt =>
      simp only [List.takeWhile_cons, hy, List.findIdx?_cons, BEq.rfl, ↓reduceIte,
        List.length_cons, List.getElem?_cons_succ, show (Ordering.lt == .eq) = false from rfl,
        Bool.false_eq_true]
      revert ih
      cases xs[(xs.takeWhile fun y => compare y x == .lt).length]? with
      | none => intro ih; simp only [] at ih; rw [Option.map_map]; revert ih; cases List.findIdx? _ xs <;> simp
      | some z =>
        simp only []
        split
        · intro ih
          cases hf : xs.findIdx? _ with
          | none => rw [hf] at ih; simp at ih
          | some j => rw [hf] at ih; simp at ih ⊢; omega
        · intro ih
          cases hf : xs.findIdx? _ with
          | none => rfl
          | some j => rw [hf] at ih; simp at ih
    | eq => simp [hy, List.findIdx?_cons]
    | gt =>
      have : (y :: xs).findIdx? (fun y => compare y x == .eq) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hy]; rfl
        · have hyz := h.1 z hz
          have : compare z x = .gt := Std.TransCmp.gt_of_isGE_of_gt
            (by rw [Std.OrientedOrd.eq_swap]; revert hyz; cases compare y z <;> decide) hy
          rw [this]; rfl
      rw [this]
      simp [hy]

/-- No element of the list is greater than the one after it. -/
def NoDrop : List T → Prop
  | a :: b :: xs => compare a b ≠ .gt ∧ NoDrop (b :: xs)
  | _ => True

theorem noDrop_iff (xs : List T) :
    NoDrop xs ↔ ∀ i (h : i + 1 < xs.length), compare xs[i] xs[i + 1] ≠ .gt := by
  induction xs with
  | nil => simp [NoDrop]
  | cons a xs ih =>
    cases xs with
    | nil => simp [NoDrop]
    | cons b xs =>
      rw [NoDrop, ih]
      constructor
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact h i (by simpa using hi)
      · exact fun h => ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

theorem noDrop_pairwise [Std.TransOrd T] (xs : List T) :
    NoDrop xs ↔ xs.Pairwise fun a b => (compare a b).isLE := by
  induction xs with
  | nil => simp [NoDrop]
  | cons a xs ih =>
    cases xs with
    | nil => simp [NoDrop]
    | cons b xs =>
      rw [NoDrop, ih, List.pairwise_cons (a := a) (l := b :: xs)]
      refine and_congr_left fun h => ?_
      constructor
      · intro h0 c hc
        have h0 : (compare a b).isLE := by revert h0; cases compare a b <;> simp
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h0
        · exact Std.TransOrd.isLE_trans h0 ((List.pairwise_cons.1 h).1 c hc)
      · intro h
        have := h b List.mem_cons_self
        revert this; cases compare a b <;> simp

theorem isSorted_loop {b : T → Option Bool × Option T → Id (ForInStep (Option Bool × Option T))}
    (h : ∀ x previous, b x (none, previous) =
      if previous.any (fun p => compare p x = .gt) then pure (.done (some false, previous))
      else pure (.yield (none, some x))) (xs : List T) (previous : Option T) :
    ∃ s, forIn xs (none, previous) b = pure s ∧
      (s.1.getD true = true ↔ NoDrop (previous.toList ++ xs)) := by
  induction xs generalizing previous with
  | nil => exact ⟨(none, previous), rfl, by cases previous <;> simp [NoDrop]⟩
  | cons x xs ih =>
    simp only [List.forIn_cons, h]
    cases previous with
    | none =>
      obtain ⟨s, hs, he⟩ := ih (some x)
      exact ⟨s, by simpa using hs, by simpa using he⟩
    | some p =>
      by_cases hp : compare p x = .gt
      · exact ⟨(some false, some p), by simp [hp], by simp [NoDrop, hp]⟩
      · obtain ⟨s, hs, he⟩ := ih (some x)
        exact ⟨s, by simpa [hp] using hs, by simpa [NoDrop, hp] using he⟩

/-- `is_sorted()` is whether no element is greater than the one after it (std.list-searching). -/
theorem isSorted_iff (xs : List T) :
    isSorted xs = true ↔
      ∀ i (h : i + 1 < xs.length), compare xs[i] xs[i + 1] ≠ .gt := by
  rw [← noDrop_iff]
  dsimp only [isSorted]
  obtain ⟨s, hs, he⟩ := isSorted_loop (b := fun x s =>
    if s.2.any (fun p => compare p x = .gt) then pure (.done (some false, s.2))
    else pure (.yield (none, some x))) (by intro x p; rfl) xs none
  refine Iff.trans ?_ he
  refine Bool.eq_iff_iff.1 ((congrArg Id.run (congrArg (· >>= _) hs)).trans ?_)
  simp only [pure_bind]
  cases s.1 <;> rfl

/-- Of a total preorder, that is whether every element is at most each one after it. -/
theorem isSorted_pairwise [Std.TransOrd T] (xs : List T) :
    isSorted xs = true ↔ xs.Pairwise fun a b => (compare a b).isLE := by
  rw [isSorted_iff, ← noDrop_iff, noDrop_pairwise]

end

/-! ## Comparing with `eq` -/

section
variable [BEq T]

/-- `contains(x)` asks each element whether it equals `x` (std.list-searching). -/
theorem contains_eq (xs : List T) (x : T) : contains xs x = xs.any (· == x) :=
  congrArg Id.run (any_pure (m := Id) (· == x) xs)

theorem indexOf_eq (xs : List T) (x : T) :
    indexOf xs x = (xs.findIdx? (· == x)).map Int.ofNat :=
  congrArg Id.run (findIndex_pure (m := Id) (· == x) xs)

theorem beq_iff (xs ys : List T) :
    (xs == ys) = true ↔ xs.length = ys.length ∧
      ∀ i (h : i < xs.length) (h' : i < ys.length), (xs[i] == ys[i]) = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.cons_beq_cons, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, hl, h⟩
        refine ⟨by simp [hl], fun i hi hi' => ?_⟩
        cases i with
        | zero => exact h0
        | succ i => exact h i (by simpa using hi) (by simpa using hi')
      · rintro ⟨hl, h⟩
        exact ⟨h 0 (by simp) (by simp), by simpa using hl,
          fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi')⟩

/-- `starts_with(prefix)` is whether the list is as long as `prefix` or longer, with each of its
first elements equal to the one of `prefix` at its index (std.list-searching). -/
theorem startsWith_iff (xs pre : List T) :
    startsWith xs pre = true ↔ pre.length ≤ xs.length ∧
      ∀ i (h : i < xs.length) (h' : i < pre.length), (xs[i] == pre[i]) = true := by
  rw [startsWith, take_eq, beq_iff]
  simp only [len, Int.toNat_natCast, List.length_take, List.getElem_take]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi hi' => h i (by omega) hi'⟩
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi hi' => h i (by omega) hi'⟩

/-- `ends_with(suffix)` is the same of the last elements (std.list-searching). -/
theorem endsWith_iff (xs suffix : List T) :
    endsWith xs suffix = true ↔ suffix.length ≤ xs.length ∧
      ∀ i (h : xs.length - suffix.length + i < xs.length) (h' : i < suffix.length),
        (xs[xs.length - suffix.length + i] == suffix[i]) = true := by
  rw [endsWith, takeLast_eq, beq_iff]
  simp only [len, Int.toNat_natCast, List.length_drop, List.getElem_drop]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi hi' => h i (by omega) hi'⟩
  · rintro ⟨hl, h⟩
    exact ⟨by omega, fun i hi hi' => h i (by omega) hi'⟩

end

end Stilt.Library.Lists
