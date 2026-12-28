import Stilt.Maps.Parts

/-!
# What the `make` of a set and of a map keeps

`setMake` and `mapMake` build a set and a map from a list, as the accessors of meta.shapes do,
by the calculus's own `insert`. The laws are those that meta.shape-accessors states. A set keeps
the first of equal elements (`setMake_snoc`): adding one more element adds it at the end when
none is equal to it, and otherwise changes nothing. A map keeps the last value of equal keys
(`find_mapMake`) at the position of the first (`keys_mapMake`), so its keys are what `setMake`
gives of the keys. On a set's or a map's own elements each gives them back (`setMake_self`,
`mapMake_self`), so `make` after `get` loses a map's default and nothing else.

Elements compare by the structural `Eq` of key types, as in the rest of the calculus: an `Eq` that
the program writes for an element type is outside it.
-/

namespace Stilt.Staging

open Value

/-! ## The structural `Eq` is symmetric and transitive -/

mutual

theorem keyEq_symm : ∀ {a b : Value}, a.keyEq b = true → b.keyEq a = true
  | .int _, .int _, h | .bool _, .bool _, h | .str _, .str _, h => by
    simp only [keyEq, beq_iff_eq] at h ⊢; exact h.symm
  | .unit, .unit, _ => rfl
  | .record _ _, .record _ _, h => by
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1.symm, fieldsKeyEq_symm h.2⟩
  | .variant _ _ _, .variant _ _ _, h => by
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, payloadKeyEq_symm h.2⟩
  | .list _, .list _, h => by simp only [keyEq] at h ⊢; exact payloadKeyEq_symm h

theorem fieldsKeyEq_symm : ∀ {fs gs : List (Name × Value)}, keyEq.fieldsKeyEq fs gs = true →
    keyEq.fieldsKeyEq gs fs = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [keyEq.fieldsKeyEq, Bool.and_eq_true] at h ⊢
    exact ⟨keyEq_symm h.1, fieldsKeyEq_symm h.2⟩

theorem payloadKeyEq_symm : ∀ {vs ws : List Value}, keyEq.payloadKeyEq vs ws = true →
    keyEq.payloadKeyEq ws vs = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [keyEq.payloadKeyEq, Bool.and_eq_true] at h ⊢
    exact ⟨keyEq_symm h.1, payloadKeyEq_symm h.2⟩

end

mutual

theorem keyEq_trans : ∀ (a : Value) {b c : Value}, a.keyEq b = true → b.keyEq c = true → a.keyEq c = true
  | .int _, .int _, .int _, h, h' | .bool _, .bool _, .bool _, h, h' | .str _, .str _, .str _, h, h' => by
    simp only [keyEq, beq_iff_eq] at h h' ⊢; exact h.trans h'
  | .unit, .unit, .unit, _, _ => rfl
  | .record _ fs, .record _ _, .record _ _, h, h' => by
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
    exact ⟨h.1.trans h'.1, fieldsKeyEq_trans fs h.2 h'.2⟩
  | .variant _ _ us, .variant _ _ _, .variant _ _ _, h, h' => by
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
    exact ⟨⟨h.1.1.trans h'.1.1, h.1.2.trans h'.1.2⟩, payloadKeyEq_trans us h.2 h'.2⟩
  | .list us, .list _, .list _, h, h' => by
    simp only [keyEq] at h h' ⊢; exact payloadKeyEq_trans us h h'

theorem fieldsKeyEq_trans : ∀ (fs : List (Name × Value)) {gs hs : List (Name × Value)}, keyEq.fieldsKeyEq fs gs = true →
    keyEq.fieldsKeyEq gs hs = true → keyEq.fieldsKeyEq fs hs = true
  | [], [], [], _, _ => rfl
  | (_, a) :: fs, _ :: _, _ :: _, h, h' => by
    simp only [keyEq.fieldsKeyEq, Bool.and_eq_true] at h h' ⊢
    exact ⟨keyEq_trans a h.1 h'.1, fieldsKeyEq_trans fs h.2 h'.2⟩

theorem payloadKeyEq_trans : ∀ (us : List Value) {vs ws : List Value}, keyEq.payloadKeyEq us vs = true →
    keyEq.payloadKeyEq vs ws = true → keyEq.payloadKeyEq us ws = true
  | [], [], [], _, _ => rfl
  | a :: us, _ :: _, _ :: _, h, h' => by
    simp only [keyEq.payloadKeyEq, Bool.and_eq_true] at h h' ⊢
    exact ⟨keyEq_trans a h.1 h'.1, payloadKeyEq_trans us h.2 h'.2⟩

end

/-- Equal keys are equal to the same keys. -/
theorem keyEq_congr {a b : Value} (h : a.keyEq b = true) (c : Value) : a.keyEq c = b.keyEq c := by
  rw [Bool.eq_iff_iff]
  exact ⟨keyEq_trans _ (keyEq_symm h), keyEq_trans _ h⟩

/-! ## Sets -/

/-- The set that `make` builds from a list. -/
def setMake (xs : List Value) : List Value := Keys.insertAll [] xs

theorem insertAll_append : ∀ (ks xs ys : List Value),
    Keys.insertAll ks (xs ++ ys) = Keys.insertAll (Keys.insertAll ks xs) ys
  | _, [], _ => rfl
  | ks, x :: xs, ys => by
    simp only [List.cons_append, Keys.insertAll]
    exact insertAll_append (Keys.insert x ks) xs ys

theorem has_congr {x y : Value} (h : x.keyEq y = true) (ks : List Value) : Keys.has x ks = Keys.has y ks := by
  unfold Keys.has
  rw [show x.keyEq = y.keyEq from funext (keyEq_congr h)]

theorem has_insert (x y : Value) (ks : List Value) :
    Keys.has x (Keys.insert y ks) = (Keys.has x ks || x.keyEq y) := by
  unfold Keys.insert
  split
  · rename_i h
    cases hxy : x.keyEq y with
    | false => simp
    | true => rw [has_congr hxy, h]; rfl
  · simp [Keys.has]

theorem has_insertAll (x : Value) : ∀ (xs ks : List Value),
    Keys.has x (Keys.insertAll ks xs) = (Keys.has x ks || Keys.has x xs)
  | [], ks => by simp [Keys.insertAll, Keys.has]
  | y :: xs, ks => by
    rw [Keys.insertAll, has_insertAll x xs, has_insert]
    simp [Keys.has, Bool.or_assoc]

/-- A set holds an element equal to `x` exactly when its list does. -/
theorem has_setMake (x : Value) (xs : List Value) : Keys.has x (setMake xs) = Keys.has x xs := by
  rw [setMake, has_insertAll]; rfl

/-- **A set's `make` keeps the first of equal elements** (meta.shape-accessors): one more element
goes at the end when no element before it is equal, and is dropped otherwise. -/
theorem setMake_snoc (xs : List Value) (x : Value) :
    setMake (xs ++ [x]) = if Keys.has x xs then setMake xs else setMake xs ++ [x] := by
  rw [setMake, insertAll_append]
  show Keys.insert x (setMake xs) = _
  rw [Keys.insert, has_setMake]

/-- No two elements are equal, each one that comes later compared with each before it. -/
def Distinct (ks : List Value) : Prop := ks.Pairwise fun a b => b.keyEq a = false

/-- The elements of the set that `make` gives are distinct. -/
theorem setMake_distinct (xs : List Value) : Distinct (setMake xs) := by
  suffices h : ∀ (xs ks : List Value), Distinct ks → Distinct (Keys.insertAll ks xs) from h xs [] .nil
  intro xs
  induction xs with
  | nil => intro ks h; exact h
  | cons x xs ih =>
    intro ks h
    refine ih _ ?_
    unfold Keys.insert
    split
    · exact h
    · rename_i hx
      refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      simp only [Keys.has, List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hx
      exact hx a ha

/-- **`make` gives back a set from its own elements**, in their order. -/
theorem setMake_self {ks : List Value} (h : Distinct ks) : setMake ks = ks := by
  suffices hs : ∀ (xs ks : List Value), Distinct (ks ++ xs) → Keys.insertAll ks xs = ks ++ xs from
    hs ks [] h
  intro xs
  induction xs with
  | nil => intro ks _; simp [Keys.insertAll]
  | cons x xs ih =>
    intro ks h
    have hx : Keys.has x ks = false := by
      simp only [Keys.has, List.any_eq_false, Bool.not_eq_true]
      exact fun a ha => (List.pairwise_append.1 h).2.2 a ha x (by simp)
    rw [Keys.insertAll, Keys.insert, hx]
    have := ih (ks ++ [x]) (by simpa using h)
    simpa using this

/-! ## Maps -/

/-- The entries of the map that `make` builds from a list. -/
def mapMake (es : List (Value × Value)) : List (Value × Value) :=
  es.foldl (fun m e => Entries.insert e.1 e.2 m) []

theorem mapMake_snoc (es : List (Value × Value)) (e : Value × Value) :
    mapMake (es ++ [e]) = Entries.insert e.1 e.2 (mapMake es) := by
  simp [mapMake, List.foldl_append]

theorem keys_insert (k v : Value) (m : List (Value × Value)) :
    (Entries.insert k v m).map Prod.fst = Keys.insert k (m.map Prod.fst) := by
  have hh : Keys.has k (m.map Prod.fst) = Entries.has k m := by
    simp [Keys.has, Entries.has, List.any_map, Function.comp_def]
  unfold Entries.insert Keys.insert
  rw [hh]
  split
  · rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply]
    split <;> rfl
  · simp

/-- **A map's `make` keeps each key at the position of the first of its equals**
(meta.shape-accessors). -/
theorem keys_mapMake (es : List (Value × Value)) : (mapMake es).map Prod.fst = setMake (es.map Prod.fst) := by
  suffices h : ∀ (es m : List (Value × Value)),
      (es.foldl (fun m e => Entries.insert e.1 e.2 m) m).map Prod.fst =
        Keys.insertAll (m.map Prod.fst) (es.map Prod.fst) from h es []
  intro es
  induction es with
  | nil => intro m; rfl
  | cons e es ih => intro m; rw [List.foldl_cons, ih, keys_insert]; rfl

theorem find_insert (k k' v : Value) (m : List (Value × Value)) :
    Entries.find k (Entries.insert k' v m) = if k.keyEq k' then some v else Entries.find k m := by
  unfold Entries.insert Entries.find
  cases hk : k.keyEq k' with
  | true =>
    simp only [ite_true]
    split
    · rename_i hh
      simp only [Entries.has, List.any_eq_true] at hh
      obtain ⟨e, he, hke⟩ := hh
      rw [List.find?_map]
      have hp : ((fun e : Value × Value => k.keyEq e.1) ∘
          fun e : Value × Value => if k'.keyEq e.1 then (e.1, v) else e) = fun e => k'.keyEq e.1 := by
        funext e; simp only [Function.comp_apply, keyEq_congr hk]; split <;> rfl
      rw [hp]
      cases hf : m.find? (fun e => k'.keyEq e.1) with
      | none => exact absurd hke (by simpa using List.find?_eq_none.1 hf e he)
      | some e' =>
        have := List.find?_some hf
        simp only [Option.map_some, this, ite_true]
    · rename_i hh
      have hn : m.find? (fun e => k.keyEq e.1) = none := by
        rw [List.find?_eq_none]
        intro e he hke
        refine hh (List.any_eq_true.2 ⟨e, he, ?_⟩)
        rwa [← keyEq_congr hk]
      simp [List.find?_append, hn, hk]
  | false =>
    have hne : ∀ e : Value × Value, k'.keyEq e.1 = true → k.keyEq e.1 = false := fun e he => by
      cases h : k.keyEq e.1 with
      | false => rfl
      | true => rw [keyEq_trans _ h (keyEq_symm he)] at hk; cases hk
    split
    · rw [List.find?_map]
      have hp : ((fun e : Value × Value => k.keyEq e.1) ∘
          fun e : Value × Value => if k'.keyEq e.1 then (e.1, v) else e) = fun e => k.keyEq e.1 := by
        funext e; simp only [Function.comp_apply]; split <;> rfl
      rw [hp]
      cases hf : m.find? (fun e => k.keyEq e.1) with
      | none => rfl
      | some e =>
        have := List.find?_some hf
        cases hke : k'.keyEq e.1 with
        | false => simp [hke]
        | true => rw [hne e hke] at this; cases this
    · simp [List.find?_append, hk]

/-- **A map's `make` keeps the last value of equal keys** (meta.shape-accessors): what it finds
for a key is what the first entry from the end with an equal key has. -/
theorem find_mapMake (k : Value) (es : List (Value × Value)) :
    Entries.find k (mapMake es) = Entries.find k es.reverse := by
  suffices h : ∀ l : List (Value × Value), Entries.find k (mapMake l.reverse) = Entries.find k l by
    simpa using h es.reverse
  intro l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.reverse_cons, mapMake_snoc, find_insert, ih]
    unfold Entries.find
    rw [List.find?_cons]
    cases k.keyEq e.1 <;> rfl

/-- **`make` gives back a map from its own entries**, in their order. -/
theorem mapMake_self {es : List (Value × Value)} (h : Distinct (es.map Prod.fst)) : mapMake es = es := by
  suffices hs : ∀ (xs m : List (Value × Value)), Distinct ((m ++ xs).map Prod.fst) →
      xs.foldl (fun m e => Entries.insert e.1 e.2 m) m = m ++ xs from hs es [] h
  intro xs
  induction xs with
  | nil => intro m _; simp
  | cons e xs ih =>
    intro m h
    have hx : Entries.has e.1 m = false := by
      simp only [Entries.has, List.any_eq_false, Bool.not_eq_true]
      intro a ha
      rw [List.map_append] at h
      exact (List.pairwise_append.1 h).2.2 a.1 (List.mem_map_of_mem ha) e.1 (by simp)
    rw [List.foldl_cons, Entries.insert, hx]
    have := ih (m ++ [e]) (by simpa using h)
    simpa using this

/-! ## Examples -/

/-- `[1, 2, 1]` is the set of `1` and `2`, in that order. -/
example : setMake [.int 1, .int 2, .int 1] = [.int 1, .int 2] := rfl

/-- `[("a", 1), ("b", 2), ("a", 3)]` is `a: 3, b: 2`: the last value of `"a"`, at its first
position. -/
example : mapMake [(.str "a", .int 1), (.str "b", .int 2), (.str "a", .int 3)] =
    [(.str "a", .int 3), (.str "b", .int 2)] := rfl

end Stilt.Staging
