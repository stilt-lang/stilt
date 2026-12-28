import Stilt.Library.Base

/-!
# The native functions of maps

A `Map<K, V>` is its entries in insertion order and its default, if it has one (std.maps).
Finding a key compares it with each stored key in insertion order until one is equal, the
key the receiver of `eq` and the stored key its argument (std.finding-keys). Which stored
keys an implementation skips because their hashes differ changes nothing here, since equal
keys hash equally.

The statements ask of `==` that it is an equivalence (`EquivBEq`), the law of `Eq`.
-/

namespace Stilt.Library

/-- A `Map<K, V>`: its entries in insertion order, and its default. -/
structure Map (K V : Type) where
  entries : List (K × V) := []
  default : Option V := none
  deriving DecidableEq, Repr

namespace Maps

variable {K V : Type} [BEq K]

/-- The value of the first entry whose key `k` equals. -/
def find : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: es, k => if k == k' then some v else find es k

/-- The entries once `k` has the value `v`: in place under the stored key, or at the end. -/
def set : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: es, k, v => if k == k' then (k', v) :: es else (k', v') :: set es k v

/-- The entries without the first whose key `k` equals. -/
def erase : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v) :: es, k => if k == k' then es else (k', v) :: erase es k

/-- `Map.new()`. -/
def new : Map K V := {}

/-- `Map.with_default(d)`. -/
def withDefault (d : V) : Map K V := { default := some d }

/-- `m.len()`. -/
def len (m : Map K V) : Int := m.entries.length

/-- `m.is_empty()`. -/
def isEmpty (m : Map K V) : Bool := m.entries.isEmpty

/-- `m.contains(k)`. -/
def contains (m : Map K V) (k : K) : Bool := (find m.entries k).isSome

/-- `m.get(k)`, which no default changes. -/
def get (m : Map K V) (k : K) : Option V := find m.entries k

/-- `m[k]`: the value of `k`, or else the default, or else a panic with `missing-key`. -/
def index (m : Map K V) (k : K) : Except Panic V :=
  match get m k, m.default with
  | some v, _ => .ok v
  | none, some d => .ok d
  | none, none => .error ⟨.missingKey, none⟩

/-- `m.insert(k, v)` and `m[k] = v`, as the map they leave. -/
def insert (m : Map K V) (k : K) (v : V) : Map K V := { m with entries := set m.entries k v }

/-- `m.remove(k)`: the value it gives, and the map it leaves. -/
def remove (m : Map K V) (k : K) : Option V × Map K V :=
  (find m.entries k, { m with entries := erase m.entries k })

/-- No two keys of the map are equal. -/
def Distinct (m : Map K V) : Prop := m.entries.Pairwise fun a b => (a.1 == b.1) = false

theorem distinct_new : Distinct (new : Map K V) := List.Pairwise.nil

theorem distinct_withDefault (d : V) : Distinct (withDefault d : Map K V) := List.Pairwise.nil

theorem mem_set {es : List (K × V)} {k : K} {v : V} {e : K × V} (h : e ∈ set es k v) :
    e = (k, v) ∨ ∃ e' ∈ es, e'.1 = e.1 := by
  induction es with
  | nil => simp [set] at h; exact .inl h
  | cons a es ih =>
    obtain ⟨k', v'⟩ := a
    unfold set at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · exact .inr ⟨e, List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases ih h with h | ⟨e', he, h⟩
        · exact .inl h
        · exact .inr ⟨e', List.mem_cons_of_mem _ he, h⟩

theorem erase_sublist (es : List (K × V)) (k : K) : (erase es k).Sublist es := by
  induction es with
  | nil => exact List.Sublist.refl _
  | cons a es ih =>
    unfold erase
    split
    · exact List.sublist_cons_self _ _
    · exact ih.cons_cons _

section
variable [EquivBEq K]

theorem beq_congr_left {a b : K} (h : a == b) (c : K) : (a == c) = (b == c) :=
  Bool.eq_iff_iff.2 ⟨fun h' => PartialEquivBEq.trans (BEq.symm h) h',
    fun h' => PartialEquivBEq.trans h h'⟩

theorem distinct_insert {m : Map K V} (h : Distinct m) (k : K) (v : V) :
    Distinct (insert m k v) := by
  obtain ⟨es, d⟩ := m
  simp only [Distinct, insert] at *
  induction es with
  | nil => simp [set]
  | cons a es ih =>
    obtain ⟨k', v'⟩ := a
    rw [List.pairwise_cons] at h
    unfold set
    split
    · exact List.pairwise_cons.2 h
    · rename_i hk
      refine List.pairwise_cons.2 ⟨fun e he => ?_, ih h.2⟩
      rcases mem_set he with rfl | ⟨e', he', h'⟩
      · simpa [BEq.comm] using hk
      · rw [← h']; exact h.1 e' he'

omit [EquivBEq K] in
theorem distinct_remove {m : Map K V} (h : Distinct m) (k : K) : Distinct (remove m k).2 :=
  h.sublist (erase_sublist m.entries k)

/-- The value of a key after an insertion: the one inserted, for the keys equal to it. -/
theorem get_insert (m : Map K V) (k k' : K) (v : V) :
    get (insert m k v) k' = if k' == k then some v else get m k' := by
  obtain ⟨es, d⟩ := m
  simp only [get, insert]
  induction es with
  | nil => simp [set, find]
  | cons a es ih =>
    obtain ⟨j, w⟩ := a
    unfold set
    by_cases hj : k == j
    · have h : (k' == k) = (k' == j) := by rw [BEq.comm, beq_congr_left hj, BEq.comm]
      simp only [hj, ↓reduceIte, find, h]
      split <;> rfl
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, find, ih]
      by_cases h : k' == j
      · have : (k' == k) = false := by
          rw [beq_congr_left h, BEq.comm]; simpa using hj
        simp [h, this]
      · simp [h]

theorem get_remove {m : Map K V} (h : Distinct m) (k k' : K) :
    get (remove m k).2 k' = if k' == k then none else get m k' := by
  obtain ⟨es, d⟩ := m
  simp only [get, remove, Distinct] at *
  induction es with
  | nil => simp [erase, find]
  | cons a es ih =>
    obtain ⟨j, w⟩ := a
    rw [List.pairwise_cons] at h
    unfold erase
    by_cases hj : k == j
    · have hk : (k' == k) = (k' == j) := by rw [BEq.comm, beq_congr_left hj, BEq.comm]
      simp only [hj, ↓reduceIte, find, hk]
      split
      · rename_i hj'
        have : ∀ e ∈ es, (k' == e.1) = false := fun e he => by
          rw [beq_congr_left hj']; exact h.1 e he
        clear ih h
        induction es with
        | nil => rfl
        | cons b es ih' =>
          have hb := this b List.mem_cons_self
          simp only [find, hb, Bool.false_eq_true, ↓reduceIte]
          exact ih' fun e he => this e (List.mem_cons_of_mem _ he)
      · rfl
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, find, ih h.2]
      by_cases h' : k' == j
      · have : (k' == k) = false := by rw [beq_congr_left h', BEq.comm]; simpa using hj
        simp [h', this]
      · simp [h']

end

/-- A key that has an entry keeps its position, and its stored key: an insertion changes one
value of the entries, or adds an entry at the end (std.maps, std.finding-keys). -/
theorem keys_insert (m : Map K V) (k : K) (v : V) :
    (insert m k v).entries.map Prod.fst =
      m.entries.map Prod.fst ++ if contains m k then [] else [k] := by
  obtain ⟨es, d⟩ := m
  simp only [insert, contains]
  induction es with
  | nil => simp [set, find]
  | cons a es ih =>
    obtain ⟨j, w⟩ := a
    unfold set
    by_cases hj : k == j <;> by_cases hf : (find es k).isSome <;> simp [hj, find, ih, hf]

/-- `m[k]` panics, with `missing-key`, exactly when `k` has no entry and the map has no default
(std.maps). -/
theorem index_panics {m : Map K V} {k : K} {p : Panic} :
    index m k = .error p ↔ contains m k = false ∧ m.default = none ∧ p = ⟨.missingKey, none⟩ := by
  unfold index contains get
  cases find m.entries k <;> cases m.default <;> simp [eq_comm]

end Maps

end Stilt.Library
