import Stilt.Library.Lists.Values
import Stilt.Library.Lists.Slices

/-!
# The functions of `Map` that `std/prelude.lt` writes in Stilt

Each definition is the body of its function in `std/prelude.lt`. The statements are about maps
whose stored keys are distinct (`Maps.Distinct`), which every map of a program is: `new` and
`with_default` give such a map, and `insert` and `remove` keep it so.
-/

namespace Stilt.Library.Maps

open Lists (forIn_pure push)

variable {m : Type → Type} [Monad m] {K V U : Type}

/-- `m.entries()`. -/
def entries (m : Map K V) : List (K × V) := Id.run do
  let mut out := []
  for entry in m.entries do out := push out entry
  return out

/-- `m.keys()`. -/
def keys (m : Map K V) : List K := Id.run do
  let mut out := []
  for (k, _) in m.entries do out := push out k
  return out

/-- `m.values()`. -/
def values (m : Map K V) : List V := Id.run do
  let mut out := []
  for (_, v) in m.entries do out := push out v
  return out

section
variable [BEq K]

/-- `m.extend(other)`, as the map it leaves. -/
def extend (m other : Map K V) : Map K V := Id.run do
  let mut self := m
  for (k, v) in other.entries do self := insert self k v
  return self

/-- `Map.from_entries(entries)`. -/
def fromEntries (entries : List (K × V)) : Map K V := Id.run do
  let mut out := new
  for (k, v) in entries do out := insert out k v
  return out

/-- `m.get_or(k, d)`. -/
def getOr (m : Map K V) (k : K) (d : V) : V := (get m k).getD d

/-- `m.get_or_insert(k, d)`: the value it gives, and the map it leaves. -/
def getOrInsert (m : Map K V) (k : K) (d : V) : V × Map K V := Id.run do
  let mut self := m
  if !contains self k then self := insert self k d
  return ((get self k).getD d, self)

/-- `m.retain(keep)`, which reads and writes the map that the monad holds. -/
def retain [MonadStateOf (Map K V) m] (keep : K → V → m Bool) : m Unit := do
  let self ← getThe (Map K V)
  let mut kept : Map K V := self
  for (k, v) in self.entries do
    if !(← keep k v) then kept := (remove kept k).2
  MonadStateOf.set kept

/-- `m.filter(keep)`, whose `retain` changes a copy. -/
def filter (m' : Map K V) (keep : K → V → m Bool) : m (Map K V) := do
  let mut kept := m'
  for (k, v) in m'.entries do
    if !(← keep k v) then kept := (remove kept k).2
  return kept

/-- `m.map_values(f)`. -/
def mapValues (m' : Map K V) (f : V → m U) : m (Map K U) := do
  let mut out := new
  for (k, v) in m'.entries do out := insert out k (← f v)
  return out

/-- `m.merged(other)`. -/
def merged (m other : Map K V) : Map K V := extend m other

/-- `m.clear()`, as the map it leaves. -/
def clear (m : Map K V) : Map K V := Id.run do
  let mut self := m
  for k in keys m do self := (remove self k).2
  return self

end

/-! ## Reading in order -/

/-- `entries`, `keys` and `values` follow the insertion order (std.maps). -/
theorem entries_eq (m : Map K V) : entries m = m.entries := by
  simp only [entries]
  rw [forIn_pure (fun e => [e]) (by intro x s; rfl)]
  simp

theorem keys_eq (m : Map K V) : keys m = m.entries.map Prod.fst := by
  simp only [keys]
  rw [forIn_pure (fun e => [e.1]) (by intro x s; rfl)]
  simp only [List.map_eq_flatMap]; simp

theorem values_eq (m : Map K V) : values m = m.entries.map Prod.snd := by
  simp only [values]
  rw [forIn_pure (fun e => [e.2]) (by intro x s; rfl)]
  simp only [List.map_eq_flatMap]; simp

/-! ## Inserting in turn -/

section
variable [BEq K]

/-- The map once each of `es` is inserted, in order. -/
def insertAll (m : Map K V) (es : List (K × V)) : Map K V :=
  es.foldl (fun m e => insert m e.1 e.2) m

theorem extend_eq (m other : Map K V) : extend m other = insertAll m other.entries := by
  simp only [extend]
  rw [forIn_fold (fun s e => pure (insert s e.1 e.2)) (by intro x s; rfl)]
  simp [insertAll]

theorem fromEntries_eq (es : List (K × V)) : fromEntries es = insertAll new es := by
  simp only [fromEntries]
  rw [forIn_fold (fun s e => pure (insert s e.1 e.2)) (by intro x s; rfl)]
  simp [insertAll]

theorem default_insertAll (m : Map K V) (es : List (K × V)) :
    (insertAll m es).default = m.default := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => exact ih _

theorem find_append (es fs : List (K × V)) (k : K) :
    find (es ++ fs) k = (find es k).or (find fs k) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    simp only [List.cons_append, find, ih]
    split <;> rfl

theorem find_eq_none {es : List (K × V)} {k : K} :
    find es k = none ↔ ∀ e ∈ es, (k == e.1) = false := by
  induction es with
  | nil => simp [find]
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    unfold find
    cases h : k == j <;> simp [h, ih]

variable [EquivBEq K]

theorem distinct_insertAll {m : Map K V} (h : Distinct m) (es : List (K × V)) :
    Distinct (insertAll m es) := by
  induction es generalizing m with
  | nil => exact h
  | cons e es ih => exact ih (distinct_insert h _ _)

/-- Of the entries inserted, the last with a key gives the key's value. -/
theorem get_insertAll (m : Map K V) (es : List (K × V)) (k : K) :
    get (insertAll m es) k = (find es.reverse k).or (get m k) := by
  induction es generalizing m with
  | nil => simp [insertAll, find]
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    have := ih (insert m j v)
    simp only [insertAll, List.foldl_cons, List.reverse_cons, find_append] at *
    rw [this, get_insert]
    cases find es.reverse k <;> by_cases h : k == j <;> simp [find, h]

theorem find_congr (es : List (K × V)) {k k' : K} (h : k == k') : find es k = find es k' := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨j, v⟩ := e; simp only [find, beq_congr_left h, ih]

theorem contains_congr (m : Map K V) {k k' : K} (h : k == k') : contains m k = contains m k' := by
  unfold contains
  rw [find_congr m.entries h]

theorem contains_insert (m : Map K V) (k k' : K) (v : V) :
    contains (insert m k v) k' = (k' == k || contains m k') := by
  have := get_insert m k k' v
  unfold get at this
  unfold contains
  rw [this]
  cases k' == k <;> simp

/-- The keys of the map stay where they were, and the new ones come after, in the order in
which each first appears. -/
theorem keys_insertAll (m : Map K V) (es : List (K × V)) :
    (insertAll m es).entries.map Prod.fst =
      m.entries.map Prod.fst ++
        ((es.map Prod.fst).filter fun k => !contains m k).eraseDups := by
  induction es generalizing m with
  | nil => simp [insertAll]
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    have := ih (insert m j v)
    simp only [insertAll, List.foldl_cons] at *
    rw [this, keys_insert, List.append_assoc]
    congr 1
    simp only [List.map_cons, List.filter_cons, contains_insert]
    cases hc : contains m j with
    | true =>
      simp only [↓reduceIte, List.nil_append, Bool.not_true, Bool.false_eq_true]
      congr 1
      refine List.filter_congr fun k _ => ?_
      cases hk : k == j
      · rfl
      · rw [contains_congr m hk, hc]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.eraseDups_cons,
        List.filter_filter, List.singleton_append, Bool.not_or]

/-- `from_entries` gives a key the last of its values, in the position of its first, and a
map without a default (std.map-functions). -/
theorem fromEntries_spec (es : List (K × V)) :
    (∀ k, get (fromEntries es) k = find es.reverse k) ∧
      keys (fromEntries es) = (es.map Prod.fst).eraseDups ∧
      (fromEntries es).default = none ∧ Distinct (fromEntries es) := by
  rw [fromEntries_eq, keys_eq, keys_insertAll, default_insertAll]
  refine ⟨fun k => ?_, ?_, rfl, distinct_insertAll distinct_new es⟩
  · rw [get_insertAll]; simp [get, new, find]
  · simp [new, contains, find, List.filter_eq_self.2]

theorem find_reverse {es : List (K × V)} (h : es.Pairwise fun a b => (a.1 == b.1) = false)
    (k : K) : find es.reverse k = find es k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons, find_append, ih h.2]
    simp only [find]
    by_cases hj : k == j
    · have : find es k = none := find_eq_none.2 fun e he => by
        rw [beq_congr_left hj]; exact h.1 e he
      simp [hj, this]
    · simp [hj]

theorem eraseDups_distinct {ks : List K} (h : ks.Pairwise fun a b => (a == b) = false) :
    ks.eraseDups = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.pairwise_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.2, ih h.2]
    intro a ha
    rw [BEq.comm, h.1 a ha]; rfl

/-- `merged(other)` and `extend(other)`: the values of `other` win, its new keys come after,
in its order, and the default is the receiver's (std.map-functions). -/
theorem extend_spec (m : Map K V) {other : Map K V} (h : Distinct other) :
    (∀ k, get (extend m other) k = (get other k).or (get m k)) ∧
      keys (extend m other) = keys m ++ (keys other).filter (fun k => !contains m k) ∧
      (extend m other).default = m.default := by
  rw [extend_eq, keys_eq, keys_eq, keys_eq, keys_insertAll, default_insertAll]
  refine ⟨fun k => ?_, ?_, rfl⟩
  · rw [get_insertAll, find_reverse h]; rfl
  · rw [eraseDups_distinct]
    exact (List.pairwise_map (R := fun a b => (a == b) = false).2 h).filter _

omit [EquivBEq K] in
theorem merged_eq (m other : Map K V) : merged m other = extend m other := rfl

omit [EquivBEq K] in
/-- `get_or(k, d)` gives the value of `k`, or `d`, whatever the default. -/
theorem getOr_eq (m : Map K V) (k : K) (d : V) :
    getOr m k d = match get m k with | some v => v | none => d := by
  unfold getOr; cases get m k <;> rfl

/-- `get_or_insert(k, d)` changes nothing when `k` has a value, which it gives, and otherwise
inserts `d` and gives it, whatever the default (std.map-functions). -/
theorem getOrInsert_eq (m : Map K V) (k : K) (d : V) :
    getOrInsert m k d = match get m k with | some v => (v, m) | none => (d, insert m k d) := by
  unfold getOrInsert
  cases h : get m k with
  | some v =>
    have : contains m k = true := by unfold get at h; simp [contains, h]
    simp [this, h]
  | none =>
    have : contains m k = false := by unfold get at h; simp [contains, h]
    simp [this, get_insert]

/-! ## Removing in turn -/

theorem erase_eq_filter {es : List (K × V)} (h : es.Pairwise fun a b => (a.1 == b.1) = false)
    (k : K) : erase es k = es.filter fun e => !(k == e.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, v⟩ := e
    rw [List.pairwise_cons] at h
    unfold erase
    by_cases hj : k == j
    · simp only [hj, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true]
      rw [List.filter_eq_self.2]
      intro e he
      rw [beq_congr_left hj, h.1 e he]; rfl
    · simp [hj, ih h.2]

/-- `clear()` removes every entry, and keeps the default. -/
theorem clear_eq {m : Map K V} (h : Distinct m) : clear m = { m with entries := [] } := by
  have loop : ∀ (ks : List K) (m : Map K V), Distinct m →
      ks.foldl (fun s k => (remove s k).2) m =
        { m with entries := m.entries.filter fun e => !ks.any (· == e.1) } := by
    intro ks
    induction ks with
    | nil => intro m _; simp [List.filter_eq_self.2]
    | cons k ks ih =>
      intro m h
      rw [List.foldl_cons, ih _ (distinct_remove h k)]
      simp only [remove, erase_eq_filter h, List.filter_filter, List.any_cons, Bool.not_or]
      congr 1
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
  simp only [clear]
  rw [forIn_fold (fun s k => pure (remove s k).2) (by intro x s; rfl)]
  simp only [List.foldlM_pure, loop _ _ h, keys_eq]
  refine congrArg (fun es => ({ entries := es, default := m.default } : Map K V)) ?_
  rw [List.filter_eq_nil_iff]
  intro e he
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.any_map, List.any_eq_true,
    Function.comp]
  exact ⟨e, he, BEq.rfl⟩

/-! ## With a callback -/

theorem erase_middle {pre es : List (K × V)} {e : K × V}
    (h : (pre ++ e :: es).Pairwise fun a b => (a.1 == b.1) = false) :
    erase (pre ++ e :: es) e.1 = pre ++ es := by
  obtain ⟨k, v⟩ := e
  induction pre with
  | nil => simp [erase]
  | cons a pre ih =>
    rw [List.cons_append, List.pairwise_cons] at h
    have ha : (k == a.1) = false := by rw [BEq.comm]; exact h.1 (k, v) (by simp)
    simp only [List.cons_append, erase, ha, Bool.false_eq_true, ↓reduceIte, ih h.2]

theorem foldl_remove (d : Option V) (es : List (K × V)) (bs : List Bool) (pre : List (K × V))
    (h : (pre ++ es).Pairwise fun a b => (a.1 == b.1) = false) (hl : bs.length = es.length) :
    (bs.zip es).foldl (fun s p => if p.1 then s else (remove s p.2.1).2)
        (⟨pre ++ es, d⟩ : Map K V) = ⟨pre ++ Lists.kept bs es, d⟩ := by
  induction es generalizing bs pre with
  | nil => simp [Lists.kept]
  | cons e es ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hl' : bs.length = es.length := by simpa using hl
      cases b with
      | true =>
        have := ih bs (pre ++ [e]) (by simpa using h) hl'
        simpa [Lists.kept] using this
      | false =>
        have hs : (pre ++ es).Sublist (pre ++ e :: es) :=
          (List.sublist_cons_self e es).append_left pre
        have := ih bs pre (h.sublist hs) hl'
        simpa [Lists.kept, remove, erase_middle h] using this

omit [EquivBEq K] in
theorem set_absent {es : List (K × V)} {k : K} (h : ∀ e ∈ es, (k == e.1) = false) (v : V) :
    set es k v = es ++ [(k, v)] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    simp only [List.forall_mem_cons] at h
    simp [set, h.1, ih h.2]

theorem foldl_mapValues (es : List (K × V)) (us : List U) (pre : List (K × U))
    (h : (pre.map Prod.fst ++ es.map Prod.fst).Pairwise fun a b => (a == b) = false) :
    (us.zip es).foldl (fun s p => insert s p.2.1 p.1) (⟨pre, none⟩ : Map K U) =
      ⟨pre ++ (us.zip es).map fun p => (p.2.1, p.1), none⟩ := by
  induction es generalizing us pre with
  | nil => simp
  | cons e es ih =>
    cases us with
    | nil => simp
    | cons u us =>
      have ha : ∀ a ∈ pre, (e.1 == a.1) = false := fun a ha => by
        rw [BEq.comm]
        exact (List.pairwise_append.1 h).2.2 _ (List.mem_map_of_mem ha) _ (by simp)
      have := ih us (pre ++ [(e.1, u)]) (by simpa using h)
      simpa [insert, set_absent ha] using this

variable [LawfulMonad m]

/-- `filter(keep)` calls `keep` once on each entry, in order, and keeps the entries for which
it gives `true`, in order, with the default (std.map-functions). -/
theorem filter_calls {m' : Map K V} (h : Distinct m') (keep : K → V → m Bool) :
    filter m' keep =
      (fun bs => { m' with entries := Lists.kept bs m'.entries }) <$>
        m'.entries.mapM fun e => keep e.1 e.2 := by
  dsimp only [filter]
  rw [forIn_calls (fun e => keep e.1 e.2)
    (fun s b e => if b then s else (remove s e.1).2) (by
      intro e s; simp only [map_eq_pure_bind]
      refine bind_congr fun b => ?_
      cases b <;> rfl)]
  simp only [bind_pure]
  exact map_mapM_congr fun bs hb => foldl_remove m'.default m'.entries bs [] h hb

theorem filter_pure {m' : Map K V} (h : Distinct m') (keep : K → V → Bool) :
    filter m' (fun k v => (pure (keep k v) : m Bool)) =
      pure { m' with entries := m'.entries.filter fun e => keep e.1 e.2 } := by
  simp [filter_calls h, Lists.kept_map]

omit [EquivBEq K] in
/-- `retain(keep)` is `filter(keep)` on the receiver, stored once `keep` has returned for the
last entry. -/
theorem retain_eq [MonadStateOf (Map K V) m] (keep : K → V → m Bool) :
    retain keep = (do
      let self ← getThe (Map K V)
      let kept ← filter self keep
      MonadStateOf.set kept) := by
  simp [retain, filter]

/-- So `retain` whose `keep` raises leaves the map as it was (std.natives). -/
theorem retain_raises {E : Type} {m' : Map K V} (h : Distinct m') (keep : K → V → Except E Bool) :
    Id.run ((retain fun k v => (ExceptT.mk (pure (keep k v)) : ExceptT E (StateM (Map K V)) Bool)
        ).run.run m') =
      match m'.entries.mapM fun e => keep e.1 e.2 with
      | .ok bs => (.ok (), { m' with entries := Lists.kept bs m'.entries })
      | .error e => (.error e, m') := by
  have get : Id.run ((getThe (Map K V) : ExceptT E (StateM (Map K V)) (Map K V)).run.run m') =
      (.ok m', m') := rfl
  rw [retain_eq, raise_bind, get]
  simp only [filter_calls h, bind_map_left, raise_bind, mapM_raises]
  cases m'.entries.mapM fun e => keep e.1 e.2 <;> rfl

/-- `map_values(f)` calls `f` once on each value, in order, and gives each key with its
result, in order, in a map without a default (std.map-functions). -/
theorem mapValues_calls {m' : Map K V} (h : Distinct m') (f : V → m U) :
    mapValues m' f =
      (fun us => { entries := (us.zip m'.entries).map fun p => (p.2.1, p.1) }) <$>
        m'.entries.mapM fun e => f e.2 := by
  dsimp only [mapValues]
  rw [forIn_calls (fun e => f e.2) (fun s u e => insert s e.1 u) (by
    intro e s; simp only [map_eq_pure_bind])]
  simp only [bind_pure]
  exact map_mapM_congr fun us _ => (foldl_mapValues m'.entries us [] (List.pairwise_map.2 h))

theorem mapValues_pure {m' : Map K V} (h : Distinct m') (f : V → U) :
    mapValues m' (fun v => (pure (f v) : m U)) =
      pure { entries := m'.entries.map fun e => (e.1, f e.2) } := by
  have hz : ∀ es : List (K × V), ((es.map fun e => f e.2).zip es).map (fun p => (p.2.1, p.1)) =
      es.map fun e => (e.1, f e.2) := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  simp [mapValues_calls h, hz]

end

end Stilt.Library.Maps
