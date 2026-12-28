import Stilt.Library.Lists.Changes

/-!
# Sets

A `Set<T>` is the keys of a map to `()` (std.sets). Each function's result is stated by the
list of its elements, `toList`, and `equal_iff` says when two sets are equal
(std.set-impls).
-/

namespace Stilt.Library

open Lists (push)

/-- `Set<T>`. -/
structure Set' (T : Type) where
  elements : Map T Unit := {}
  deriving DecidableEq, Repr

namespace Sets

variable {m : Type → Type} [Monad m] {T U : Type} [BEq T] [BEq U]

def new : Set' T := { elements := Maps.new }

/-- `s.insert(x)`, as the set it leaves. -/
def insert (s : Set' T) (x : T) : Set' T := { elements := Maps.insert s.elements x () }

/-- `s.remove(x)`, as the set it leaves. -/
def remove (s : Set' T) (x : T) : Set' T := { elements := (Maps.remove s.elements x).2 }

def len (s : Set' T) : Int := Maps.len s.elements

def isEmpty (s : Set' T) : Bool := Maps.isEmpty s.elements

def contains (s : Set' T) (x : T) : Bool := Maps.contains s.elements x

def toList (s : Set' T) : List T := Maps.keys s.elements

/-- `Set.from_list(xs)`. -/
def fromList (xs : List T) : Set' T := Id.run do
  let mut out := new
  for x in xs do out := insert out x
  return out

def filter (s : Set' T) (keep : T → m Bool) : m (Set' T) :=
  return fromList (← Lists.filter (toList s) keep)

def map (s : Set' T) (f : T → m U) : m (Set' U) :=
  return fromList (← Lists.map (toList s) f)

def union (s other : Set' T) : Set' T := Id.run do
  let mut out := s
  for (x, _) in other.elements.entries do out := insert out x
  return out

def intersection (s other : Set' T) : Set' T := Id.run (filter s fun x => pure (contains other x))

def difference (s other : Set' T) : Set' T := Id.run (filter s fun x => pure (!contains other x))

def symmetricDifference (s other : Set' T) : Set' T :=
  union (difference s other) (difference other s)

def isSubset (s other : Set' T) : Bool :=
  Id.run (Lists.all (toList s) fun x => pure (contains other x))

def isSuperset (s other : Set' T) : Bool := isSubset other s

def isDisjoint (s other : Set' T) : Bool :=
  !Id.run (Lists.any (toList s) fun x => pure (contains other x))

/-- The set's `Hash`: the sum of the elements' hashes, wrapping. -/
def hash (h : T → UInt64) (s : Set' T) : UInt64 := Id.run do
  let mut sum := 0
  for (x, _) in s.elements.entries do sum := sum + h x
  return sum

/-- The structural `Eq` of the record, which compares the maps: as many entries, and each key
of one has an entry in the other whose value is equal, `()` (traits.map-equality). -/
def equal (s other : Set' T) : Bool :=
  s.elements.entries.length == other.elements.entries.length &&
    s.elements.entries.all fun e => (Maps.get other.elements e.1).isSome

/-- No two elements of the set are equal. -/
def Distinct (s : Set' T) : Prop := Maps.Distinct s.elements

omit [BEq T] in
theorem toList_eq (s : Set' T) : toList s = s.elements.entries.map Prod.fst := Maps.keys_eq _

variable [EquivBEq T] [EquivBEq U]

omit [EquivBEq T] in
theorem insertAll_eq (s : Set' T) (xs : List T) :
    xs.foldl insert s = { elements := Maps.insertAll s.elements (xs.map fun x => (x, ())) } := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

omit [EquivBEq T] in
theorem fromList_eq (xs : List T) :
    fromList xs = { elements := Maps.insertAll Maps.new (xs.map fun x => (x, ())) } := by
  dsimp only [fromList]
  rw [forIn_fold (fun s x => pure (insert s x)) (by intro x s; rfl)]
  simp only [List.foldlM_pure, pure_bind, Id.run_pure, insertAll_eq]; rfl

/-- `Set.from_list(xs)` holds the elements in order of first appearance (std.sets). -/
theorem fromList_spec (xs : List T) :
    toList (fromList xs) = xs.eraseDups ∧ Distinct (fromList xs) := by
  rw [toList_eq, fromList_eq]
  refine ⟨?_, Maps.distinct_insertAll Maps.distinct_new _⟩
  rw [Maps.keys_insertAll]
  simp [Maps.new, Maps.contains, Maps.find, Function.comp_def, List.filter_eq_self.2]

omit [EquivBEq T] in
theorem contains_eq (s : Set' T) (x : T) : contains s x = (toList s).any (x == ·) := by
  rw [toList_eq]
  unfold contains Maps.contains
  induction s.elements.entries with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨y, u⟩ := e
    simp only [Maps.find, List.map_cons, List.any_cons, ← ih]
    split <;> simp_all

omit [EquivBEq T] in
/-- `insert(x)` adds `x` at the end when it is absent, and changes nothing when it is present
(std.sets). -/
theorem toList_insert (s : Set' T) (x : T) :
    toList (insert s x) = toList s ++ if contains s x then [] else [x] := by
  rw [toList_eq, toList_eq]; exact Maps.keys_insert _ _ _

/-- `remove(x)` takes out the element equal to `x`, if there is one (std.sets). -/
theorem toList_remove {s : Set' T} (h : Distinct s) (x : T) :
    toList (remove s x) = (toList s).filter fun y => !(x == y) := by
  rw [toList_eq, toList_eq]
  simp only [remove, Maps.remove, Maps.erase_eq_filter h, List.filter_map, Function.comp_def]

omit [EquivBEq T] in
theorem distinct_toList {s : Set' T} (h : Distinct s) :
    (toList s).Pairwise fun a b => (a == b) = false := by
  rw [toList_eq]; exact List.pairwise_map.2 h

/-- `filter(keep)` calls `keep` on the elements in order, and keeps those that satisfy it, in
order (std.sets). -/
theorem filter_pure [LawfulMonad m] {s : Set' T} (h : Distinct s) (keep : T → Bool) :
    toList <$> filter s (fun x => (pure (keep x) : m Bool)) = pure ((toList s).filter keep) := by
  simp only [filter, Lists.filter_pure, pure_bind, map_pure, (fromList_spec _).1]
  rw [Maps.eraseDups_distinct ((distinct_toList h).filter _)]

omit [BEq T] [EquivBEq T] in
/-- The results of `map(f)` come in order of first appearance (std.sets). -/
theorem map_pure' [LawfulMonad m] (s : Set' T) (f : T → U) :
    toList <$> map s (fun x => (pure (f x) : m U)) = pure ((toList s).map f).eraseDups := by
  simp only [map, Lists.map_pure', pure_bind, map_pure, (fromList_spec _).1]

/-- `union(other)` gives the receiver's elements, then those of `other` that it lacks
(std.sets). -/
theorem toList_union (s : Set' T) {other : Set' T} (h : Distinct other) :
    toList (union s other) =
      toList s ++ (toList other).filter fun x => !contains s x := by
  have : union s other = (toList other).foldl insert s := by
    dsimp only [union]
    rw [forIn_fold (fun s e => pure (insert s e.1)) (by intro x s; rfl), toList_eq]
    simp [List.foldl_map]
  rw [this, insertAll_eq, toList_eq, Maps.keys_insertAll, ← toList_eq]
  simp only [List.map_map, Function.comp_def, List.map_id']
  rw [Maps.eraseDups_distinct ((distinct_toList h).filter _)]; rfl

theorem toList_filter_id {s : Set' T} (h : Distinct s) (keep : T → Bool) :
    toList (Id.run (filter s fun x => pure (keep x))) = (toList s).filter keep :=
  congrArg Id.run (filter_pure (m := Id) h keep)

theorem distinct_filter (s : Set' T) (keep : T → Bool) :
    Distinct (Id.run (filter s fun x => pure (keep x))) := by
  simp only [filter, Lists.filter_pure, pure_bind, Id.run_pure]
  exact (fromList_spec _).2

/-- `intersection(other)` and `difference(other)` give the receiver's elements that are, and
that aren't, in `other`, in order (std.sets). -/
theorem toList_intersection {s : Set' T} (h : Distinct s) (other : Set' T) :
    toList (intersection s other) = (toList s).filter (contains other ·) := toList_filter_id h _

theorem toList_difference {s : Set' T} (h : Distinct s) (other : Set' T) :
    toList (difference s other) = (toList s).filter fun x => !contains other x :=
  toList_filter_id h _

/-- `symmetric_difference(other)` gives the receiver's elements that aren't in `other`, then
those of `other` that aren't in the receiver (std.sets). -/
theorem toList_symmetricDifference {s other : Set' T} (h : Distinct s) (h' : Distinct other) :
    toList (symmetricDifference s other) =
      (toList s).filter (fun x => !contains other x) ++
        (toList other).filter fun x => !contains s x := by
  have hd : Distinct (difference other s) := distinct_filter _ _
  rw [symmetricDifference, toList_union _ hd, toList_difference h, toList_difference h']
  congr 1
  rw [List.filter_eq_self]
  intro x hx
  rw [contains_eq, toList_difference h, List.any_filter]
  have hx := (List.mem_filter.1 hx).2
  rw [contains_eq] at hx
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, not_and] at hx ⊢
  exact fun y hy _ => hx y hy

omit [EquivBEq T] in
theorem isSubset_eq (s other : Set' T) : isSubset s other = (toList s).all (contains other ·) :=
  congrArg Id.run (Lists.all_pure (m := Id) _ _)

omit [EquivBEq T] in
theorem isDisjoint_eq (s other : Set' T) :
    isDisjoint s other = (toList s).all fun x => !contains other x := by
  have := congrArg Id.run (Lists.any_pure (m := Id) (contains other ·) (toList s))
  unfold isDisjoint
  rw [this]
  simp [List.all_eq_not_any_not]

/-! ## Equality and hashing -/

/-- A list of distinct elements that all have an equal in another is no longer than it. -/
theorem length_le {xs ys : List T} (h : xs.Pairwise fun a b => (a == b) = false)
    (hs : ∀ x ∈ xs, ys.any (x == ·) = true) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 (hs x List.mem_cons_self)
    have hl := List.length_eraseP_of_mem (p := (x == ·)) hy hxy
    have hp := List.length_pos_of_mem hy
    have := ih (ys := ys.eraseP (x == ·)) h.2 fun z hz => by
      obtain ⟨w, hw, hzw⟩ := List.any_eq_true.1 (hs z (List.mem_cons_of_mem _ hz))
      refine List.any_eq_true.2 ⟨w, (List.mem_eraseP_of_neg ?_).2 hw, hzw⟩
      intro hxw
      have := PartialEquivBEq.trans hxw (BEq.symm hzw)
      rw [h.1 z hz] at this; cases this
    simp only [List.length_cons]; omega

/-- Two sets are equal exactly when they hold the same elements, in any order
(std.set-impls). -/
theorem equal_iff {s other : Set' T} (h : Distinct s) (h' : Distinct other) :
    equal s other = true ↔ ∀ x, contains s x = contains other x := by
  have hs : equal s other = true ↔ (toList s).length = (toList other).length ∧
      ∀ x ∈ toList s, contains other x = true := by
    simp only [equal, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, toList_eq, List.length_map,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  have hd := distinct_toList h
  have hd' := distinct_toList h'
  have mem : ∀ {s : Set' T} {x : T}, x ∈ toList s → contains s x = true := fun {s x} hx => by
    rw [contains_eq]; exact List.any_eq_true.2 ⟨x, hx, BEq.rfl⟩
  rw [hs]
  constructor
  · rintro ⟨hl, hsub⟩ x
    rw [Bool.eq_iff_iff]
    constructor
    · intro hx
      rw [contains_eq] at hx
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hx
      have := hsub y hy
      rwa [contains, ← Maps.contains_congr _ hxy] at this
    · intro hx
      rw [contains_eq] at hx
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hx
      rw [contains, Maps.contains_congr _ hxy]
      cases hc : contains s y with
      | true => exact hc
      | false =>
        have hlt := List.length_eraseP_of_mem (p := (y == ·)) hy BEq.rfl
        have hp := List.length_pos_of_mem hy
        have := length_le (ys := (toList other).eraseP (y == ·)) hd fun z hz => by
          have hz' := hsub z hz
          rw [contains_eq] at hz'
          obtain ⟨w, hw, hzw⟩ := List.any_eq_true.1 hz'
          refine List.any_eq_true.2 ⟨w, (List.mem_eraseP_of_neg ?_).2 hw, hzw⟩
          intro hyw
          have hyz := PartialEquivBEq.trans hyw (BEq.symm hzw)
          have := mem hz
          rw [contains, ← Maps.contains_congr _ hyz] at this
          rw [contains, this] at hc; cases hc
        omega
  · intro heq
    refine ⟨Nat.le_antisymm (length_le hd fun x hx => ?_) (length_le hd' fun x hx => ?_),
      fun x hx => heq x ▸ mem hx⟩
    · rw [← contains_eq, ← heq]; exact mem hx
    · rw [← contains_eq, heq]; exact mem hx

/-- The sum of the hashes, from the last. -/
def sum (h : T → UInt64) (xs : List T) : UInt64 := xs.foldr (fun x n => h x + n) 0

omit [BEq T] [EquivBEq T] in
theorem hash_eq_sum (h : T → UInt64) (s : Set' T) : hash h s = sum h (toList s) := by
  have : ∀ (xs : List T) (n : UInt64), xs.foldl (fun n x => n + h x) n = n + sum h xs := by
    intro xs
    induction xs with
    | nil => simp [sum]
    | cons x xs ih => intro n; rw [List.foldl_cons, ih]; simp [sum, UInt64.add_assoc]
  dsimp only [hash]
  rw [forIn_fold (fun n e => pure (n + h e.1)) (by intro x s; rfl), toList_eq]
  have := this (s.elements.entries.map Prod.fst) 0
  simp only [List.foldl_map, UInt64.zero_add] at this
  simp [this]

omit [EquivBEq T] in
theorem sum_eraseP {h : T → UInt64} (hh : ∀ a b, (a == b) = true → h a = h b) {x : T}
    {ys : List T} (hx : ys.any (x == ·) = true) :
    sum h ys = h x + sum h (ys.eraseP (x == ·)) := by
  induction ys with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : x == y
    · simp [sum, hy, hh x y hy]
    · have hy : (x == y) = false := by simpa using hy
      have := ih (by simpa [hy] using hx)
      simp only [sum, List.foldr_cons, List.eraseP_cons, hy, Bool.false_eq_true, ↓reduceIte] at this ⊢
      rw [this, ← UInt64.add_assoc, UInt64.add_comm (h y), UInt64.add_assoc]

/-- Sets that are equal hash equally, whatever the order of their elements, when equal elements
do (std.set-impls). -/
theorem hash_equal {h : T → UInt64} (hh : ∀ a b, (a == b) = true → h a = h b)
    {s other : Set' T} (hd : Distinct s) (hd' : Distinct other) (he : equal s other = true) :
    hash h s = hash h other := by
  rw [hash_eq_sum, hash_eq_sum]
  have he := (equal_iff hd hd').1 he
  simp only [contains_eq] at he
  have hd := distinct_toList hd
  have hd' := distinct_toList hd'
  generalize toList s = xs at *
  generalize toList other = ys at *
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := he y; simp at this
  | cons x xs ih =>
    rw [List.pairwise_cons] at hd
    have hx : ys.any (x == ·) = true := by rw [← he]; simp
    rw [sum_eraseP hh hx, ← ih hd.2 (ys.eraseP (x == ·)) (hd'.sublist List.eraseP_sublist) ?_]
    · rfl
    · intro z
      have hz := he z
      rw [List.any_cons] at hz
      by_cases hzx : z == x
      · have h1 : xs.any (z == ·) = false := by
          rw [List.any_eq_false]
          intro w hw hzw
          have := PartialEquivBEq.trans (BEq.symm hzx) hzw
          rw [hd.1 w hw] at this; cases this
        have h2 : (ys.eraseP (x == ·)).any (z == ·) = false := by
          clear hz ih he
          induction ys with
          | nil => rfl
          | cons y ys ih' =>
            rw [List.pairwise_cons] at hd'
            rw [List.eraseP_cons]
            by_cases hy : x == y
            · simp only [hy, ↓reduceIte]
              rw [List.any_eq_false]
              intro w hw hzw
              have := PartialEquivBEq.trans (BEq.symm (PartialEquivBEq.trans hzx hy)) hzw
              rw [hd'.1 w hw] at this; cases this
            · have hy : (x == y) = false := by simpa using hy
              have hzy : (z == y) = false := by rw [Maps.beq_congr_left hzx]; exact hy
              simp only [hy, Bool.false_eq_true, ↓reduceIte, List.any_cons, hzy, Bool.false_or]
              exact ih' hd'.2 (by simpa [hy] using hx)
        rw [h1, h2]
      · have hzx : (z == x) = false := by simpa using hzx
        rw [hzx, Bool.false_or] at hz
        rw [hz, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨w, hw, hzw⟩
          refine ⟨w, (List.mem_eraseP_of_neg ?_).2 hw, hzw⟩
          intro hxw
          have := PartialEquivBEq.trans hzw (BEq.symm hxw)
          rw [hzx] at this; cases this
        · rintro ⟨w, hw, hzw⟩
          exact ⟨w, List.mem_of_mem_eraseP hw, hzw⟩

end Sets

end Stilt.Library
