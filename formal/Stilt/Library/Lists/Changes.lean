import Stilt.Library.Lists.Sort
import Stilt.Library.Maps.Functions

/-!
# Changing a list, and grouping it by a key

What `swap`, `retain`, `deduped` and `distinct` do (std.list-changes), and the maps that
`group_by` and `count_by` give (std.list-functions).
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] {T U K : Type}

/-! ## `swap` -/

/-- `swap(i, j)` of two valid indexes exchanges the two elements and leaves the others
(std.list-changes). -/
theorem swap_ok {xs : List T} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    swap xs i j = .ok ((xs.set i xs[j]).set j xs[i]) := by
  have h : ∀ {ys : List T} {k : Nat} (hk : k < ys.length), index ys k = .ok ys[k] := by
    intro ys k hk; simp [index, get_natCast, List.getElem?_eq_getElem hk]
  have hs : ∀ {ys : List T} {k : Nat} (x : T), k < ys.length → store ys k x = .ok (ys.set k x) := by
    intro ys k x hk
    simp only [store, Int.toNat_natCast]
    exact ite_eq_left ⟨by omega, by simp only [len]; omega⟩
  simp only [swap, h hi, h hj, hs _ hi, bind, Except.bind, pure, Except.pure]
  rw [hs _ (by simpa using hj)]

theorem getElem_swap {xs : List T} {i j k : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hk : k < xs.length) :
    ((xs.set i xs[j]).set j xs[i])[k]'(by simpa using hk) =
      if k = j then xs[i] else if k = i then xs[j] else xs[k] := by
  simp only [List.getElem_set, eq_comm (a := j), eq_comm (a := i)]

/-- `swap` panics, with `bounds`, exactly when an index isn't valid (std.list-changes). -/
theorem swap_panics {xs : List T} {i j : Int} {p : Panic} :
    swap xs i j = .error p ↔
      ¬ ((0 ≤ i ∧ i < len xs) ∧ 0 ≤ j ∧ j < len xs) ∧ p = ⟨.bounds, none⟩ := by
  by_cases hi : 0 ≤ i ∧ i < len xs
  · by_cases hj : 0 ≤ j ∧ j < len xs
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
      have := swap_ok (xs := xs) (i := i) (j := j) (by simp only [len] at hi; omega)
        (by simp only [len] at hj; omega)
      simp only [this, hi, hj]; simp
    · have : swap xs i j = .error ⟨.bounds, none⟩ := by
        simp only [swap, index, get_eq_some hi, get_eq_none.2 hj]; rfl
      simp [this, hj, eq_comm]
  · have : swap xs i j = .error ⟨.bounds, none⟩ := by
      simp only [swap, index, get_eq_none.2 hi]; rfl
    simp [this, hi, eq_comm]

/-! ## `retain` -/

/-- `retain(keep)` is `filter(keep)` on the receiver, stored once `keep` has returned for the
last element (std.list-changes). -/
theorem retain_eq [LawfulMonad m] [MonadStateOf (List T) m] (keep : T → m Bool) :
    retain keep = (do
      let self ← getThe (List T)
      let kept ← filter self keep
      set (σ := List T) kept) := by
  simp [retain, filter]

/-- `retain(keep)` keeps the elements that satisfy `keep`, in order, and leaves the list as it
was when `keep` raises (std.natives, std.list-changes). -/
theorem retain_raises {E : Type} (xs : List T) (keep : T → Except E Bool) :
    Id.run ((retain fun x => (ExceptT.mk (pure (keep x)) : ExceptT E (StateM (List T)) Bool)
        ).run.run xs) =
      match xs.mapM keep with
      | .ok bs => (.ok (), kept bs xs)
      | .error e => (.error e, xs) := by
  have get : Id.run ((getThe (List T) : ExceptT E (StateM (List T)) (List T)).run.run xs) =
      (.ok xs, xs) := rfl
  rw [retain_eq, raise_bind, get]
  simp only [filter_calls, bind_map_left, raise_bind, mapM_raises]
  cases xs.mapM keep <;> rfl

/-! ## `deduped` and `distinct` -/

section
variable [BEq T]

/-- The elements that differ from the one before them, `previous` before the first. -/
def changed : Option T → List T → List T
  | _, [] => []
  | previous, x :: xs => if previous != some x then x :: changed (some x) xs else changed (some x) xs

omit [BEq T] in
theorem last_push (xs : List T) (x : T) : last (push xs x) = some x := by
  simp [last_eq, push]

/-- `deduped()` keeps an element exactly when it differs from the one before it, so each run
of equal neighbours once (std.list-changes). -/
theorem deduped_eq [PartialEquivBEq T] (xs : List T) : deduped xs = changed none xs := by
  have h : ∀ (xs out : List T) (previous : Option T),
      (∀ x, (last out != some x) = (previous != some x)) →
      Id.run (forIn xs out fun x out =>
        if last out != some x then pure (.yield (push out x)) else pure (.yield out)) =
        out ++ changed previous xs := by
    intro xs
    induction xs with
    | nil => simp [changed]
    | cons x xs ih =>
      intro out previous h
      simp only [List.forIn_cons, h x, changed]
      by_cases hx : previous != some x
      · simp only [hx, ↓reduceIte, pure_bind]
        rw [ih (push out x) (some x) (by simp [last_push])]
        simp [push]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, pure_bind]
        refine ih out (some x) fun y => ?_
        rw [h y]
        cases previous with
        | none => exact absurd (rfl : (none != some x) = true) hx
        | some p =>
          have hp : (p == x) = true := by
            simp only [bne, Option.some_beq_some, Bool.not_eq_false', Bool.not_eq_true] at hx
            exact hx
          simp only [bne, Option.some_beq_some]
          congr 1
          exact Bool.eq_iff_iff.2 ⟨fun h => PartialEquivBEq.trans (BEq.symm hp) h,
            fun h => PartialEquivBEq.trans hp h⟩
  have := h xs [] none (by intro x; rfl)
  simpa [deduped] using this

/-! ## The verbs that store what a function gives -/

/-- `xs.reverse()`. -/
def reverse [MonadStateOf (List T) m] : m Unit := do
  set (σ := List T) (reversed (← getThe (List T)))

/-- `xs.dedup()`. -/
def dedup [MonadStateOf (List T) m] : m Unit := do
  set (σ := List T) (deduped (← getThe (List T)))

/-- `xs.clear()`. -/
def clear [MonadStateOf (List T) m] : m Unit := set (σ := List T) []

/-- `reverse()` leaves the elements in reverse order, `dedup()` each run of equal neighbours once,
and `clear()` none (std.list-changes). -/
theorem verbs_leave [PartialEquivBEq T] (xs : List T) :
    (reverse (T := T) (m := StateM (List T))).run xs = pure ((), xs.reverse) ∧
      (dedup (T := T) (m := StateM (List T))).run xs = pure ((), changed none xs) ∧
      (clear (T := T) (m := StateM (List T))).run xs = pure ((), []) := by
  rw [← reversed_eq, ← deduped_eq]; exact ⟨rfl, rfl, rfl⟩

/-- `distinct()` keeps the first occurrence of each element, in order (std.list-changes). -/
theorem distinct_eq [EquivBEq T] (xs : List T) : distinct xs = xs.eraseDups := by
  have h : ∀ (xs : List T) (s : Map T Unit × List T),
      (Id.run (forIn xs s fun x s =>
        if !Maps.contains s.1 x then pure (.yield (Maps.insert s.1 x (), push s.2 x))
        else pure (.yield (s.1, s.2)))).2 =
        s.2 ++ (xs.filter fun x => !Maps.contains s.1 x).eraseDups := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro s
      simp only [List.forIn_cons, List.filter_cons]
      cases hx : Maps.contains s.1 x with
      | true => simpa using ih s
      | false =>
        simp only [Bool.not_false, ↓reduceIte, pure_bind, List.eraseDups_cons,
          List.filter_filter]
        rw [ih]
        simp only [push, Maps.contains_insert, List.append_assoc, List.singleton_append,
          Bool.not_or]
  have := h xs (Maps.new, [])
  have all : xs.filter (fun _ => true) = xs := List.filter_eq_self.2 fun _ _ => rfl
  simpa [distinct, all, Maps.contains, Maps.new, Maps.find] using this

end

/-! ## `group_by` and `count_by` -/

section
variable [BEq K]

theorem eraseDups_sublist (ks : List K) : ks.eraseDups.Sublist ks := by
  induction hn : ks.length using Nat.strongRecOn generalizing ks with
  | _ n ih =>
    cases ks with
    | nil => exact .refl _
    | cons j ks =>
      have hl := List.length_filter_le (fun b => !b == j) ks
      rw [List.eraseDups_cons]
      exact ((ih _ (by simp only [List.length_cons] at hn; omega) _ rfl).trans
        List.filter_sublist).cons_cons _

theorem eraseDups_subset {ks : List K} {k : K} (h : k ∈ ks.eraseDups) : k ∈ ks :=
  (eraseDups_sublist ks).subset h

theorem eraseDups_pairwise [EquivBEq K] (ks : List K) :
    ks.eraseDups.Pairwise fun a b => (a == b) = false := by
  induction hn : ks.length using Nat.strongRecOn generalizing ks with
  | _ n ih =>
    cases ks with
    | nil => simp
    | cons j ks =>
      have hl := List.length_filter_le (fun b => !b == j) ks
      rw [List.eraseDups_cons, List.pairwise_cons]
      refine ⟨fun a ha => ?_, ih _ (by simp only [List.length_cons] at hn; omega) _ rfl⟩
      have := (List.mem_filter.1 (eraseDups_subset ha)).2
      rw [BEq.comm]; simpa using this

/-- Inserting entries of distinct keys in an empty map gives those entries. -/
theorem insertAll_new [EquivBEq K] {es : List (K × U)}
    (h : es.Pairwise fun a b => (a.1 == b.1) = false) :
    Maps.insertAll Maps.new es = { entries := es } := by
  have loop : ∀ (es pre : List (K × U)), (pre ++ es).Pairwise (fun a b => (a.1 == b.1) = false) →
      Maps.insertAll (⟨pre, none⟩ : Map K U) es = ⟨pre ++ es, none⟩ := by
    intro es
    induction es with
    | nil => intro pre _; simp [Maps.insertAll]
    | cons e es ih =>
      intro pre h
      have ha : ∀ a ∈ pre, (e.1 == a.1) = false := fun a ha => by
        rw [BEq.comm]; exact (List.pairwise_append.1 h).2.2 _ ha _ (by simp)
      have := ih (pre ++ [e]) (by simpa using h)
      simpa [Maps.insertAll, Maps.insert, Maps.set_absent ha] using this
  exact loop es [] h

/-- One turn of `count_by`. -/
def countTurn (counts : Map K Int) (k : K) : Map K Int :=
  Maps.insert counts k ((Maps.get counts k).getD 0 + 1)

theorem countBy_calls [LawfulMonad m] (xs : List T) (key : T → m K) :
    countBy xs key = (·.foldl countTurn Maps.new) <$> xs.mapM key := by
  dsimp only [countBy]
  rw [forIn_calls key (fun s k _ => countTurn s k) (by
    intro x s; simp only [map_eq_pure_bind]; rfl)]
  simp only [bind_pure]
  refine map_mapM_congr fun ks hk => ?_
  generalize Maps.new = s
  induction ks generalizing xs s with
  | nil => rfl
  | cons k ks ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs => exact ih xs (by simpa using hk) _

/-- `count_by(key)` gives each key the number of elements that have it, and the keys come in
order of first appearance (std.list-functions). -/
theorem countBy_spec [EquivBEq K] (ks : List K) :
    Maps.keys (ks.foldl countTurn Maps.new) = ks.eraseDups ∧
      ∀ k, Maps.get (ks.foldl countTurn Maps.new) k =
        if ks.any (k == ·) then some ((ks.countP (k == ·) : Nat) : Int) else none := by
  have h : ∀ (ks : List K) (s : Map K Int),
      (ks.foldl countTurn s).entries.map Prod.fst =
        s.entries.map Prod.fst ++ (ks.filter fun k => !Maps.contains s k).eraseDups ∧
      ∀ k, Maps.get (ks.foldl countTurn s) k =
        if ks.any (k == ·) then some ((Maps.get s k).getD 0 + ((ks.countP (k == ·) : Nat) : Int))
        else Maps.get s k := by
    intro ks
    induction ks with
    | nil => intro s; simp
    | cons j ks ih =>
      intro s
      obtain ⟨h1, h2⟩ := ih (countTurn s j)
      constructor
      · rw [List.foldl_cons, h1]
        simp only [countTurn, Maps.keys_insert, List.append_assoc, List.filter_cons,
          Maps.contains_insert]
        congr 1
        cases hc : Maps.contains s j with
        | true =>
          simp only [↓reduceIte, List.nil_append, Bool.not_true, Bool.false_eq_true]
          congr 1
          refine List.filter_congr fun k _ => ?_
          cases hk : k == j
          · rfl
          · rw [Maps.contains_congr s hk, hc]; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.eraseDups_cons,
            List.filter_filter, List.singleton_append, Bool.not_or]
      · intro k
        rw [List.foldl_cons, h2]
        simp only [countTurn, Maps.get_insert, List.any_cons, List.countP_cons]
        by_cases hk : k == j
        · have : Maps.get s k = Maps.get s j := by
            have := Maps.find_congr s.entries hk
            exact this
          simp only [hk, this, ↓reduceIte, Bool.true_or, Option.getD_some]
          split
          · congr 1; omega
          · rename_i ha
            have : ks.countP (k == ·) = 0 := by
              rw [List.countP_eq_zero]
              intro a ha' hka
              exact ha (List.any_eq_true.2 ⟨a, ha', hka⟩)
            rw [this]; simp
        · simp [hk]
  have := h ks Maps.new
  rw [Maps.keys_eq]
  have all : ks.filter (fun _ => true) = ks := List.filter_eq_self.2 fun _ _ => rfl
  simpa [all, Maps.new, Maps.contains, Maps.get, Maps.find] using this

/-- What the loop of `group_by` holds once it has seen the elements of `ps`, each with its
key: the group of each key, and the keys in order of first appearance. -/
structure Grouped (ps : List (K × T)) (groups : Map K (List T)) (order : List K) : Prop where
  distinct : Maps.Distinct groups
  order : order = (ps.map Prod.fst).eraseDups
  get : ∀ k, Maps.get groups k =
    if ps.any (k == ·.1) then some ((ps.filter (k == ·.1)).map Prod.snd) else none

/-- One turn of `group_by`. -/
def groupTurn (s : Map K (List T) × List K) (p : K × T) : Map K (List T) × List K :=
  (Maps.insert (Maps.remove s.1 p.1).2 p.1 (push ((Maps.remove s.1 p.1).1.getD []) p.2),
    if !Maps.contains s.1 p.1 then push s.2 p.1 else s.2)

/-- The keys in order of first appearance, one more key added. -/
theorem eraseDups_push [EquivBEq K] (ks : List K) (k : K) :
    (ks ++ [k]).eraseDups = ks.eraseDups ++ if ks.any (k == ·) then [] else [k] := by
  induction hn : ks.length using Nat.strongRecOn generalizing ks with
  | _ n ih =>
    cases ks with
    | nil => simp [List.eraseDups_cons]
    | cons j ks =>
      rw [List.cons_append, List.eraseDups_cons, List.eraseDups_cons, List.filter_append,
        List.cons_append]
      congr 1
      by_cases hk : k == j
      · simp [hk]
      · have hk : (k == j) = false := by simpa using hk
        have hl := List.length_filter_le (fun b => !b == j) ks
        have := ih _ (by simp only [List.length_cons] at hn; omega) (ks.filter fun b => !b == j) rfl
        have hany : (ks.any fun a => !a == j && k == a) = ks.any (k == ·) := by
          congr 1; funext a
          cases ha : k == a
          · simp
          · rw [← Maps.beq_congr_left ha, hk]; rfl
        simp only [List.filter_cons, hk, Bool.not_false, ↓reduceIte, List.filter_nil, this,
          List.any_cons, Bool.false_or, List.any_filter, hany]

theorem grouped_turn [EquivBEq K] {ps : List (K × T)} {s : Map K (List T) × List K}
    (h : Grouped ps s.1 s.2) (p : K × T) :
    Grouped (ps ++ [p]) (groupTurn s p).1 (groupTurn s p).2 := by
  obtain ⟨k, x⟩ := p
  have hc : Maps.contains s.1 k = ps.any (k == ·.1) := by
    have := h.get k
    unfold Maps.get at this
    rw [Maps.contains, this]; cases ps.any (k == ·.1) <;> rfl
  refine ⟨Maps.distinct_insert (Maps.distinct_remove h.distinct k) _ _, ?_, fun k' => ?_⟩
  · simp only [groupTurn, hc, List.map_append, List.map_cons, List.map_nil, eraseDups_push,
      List.any_map, Function.comp_def, h.order]
    cases ps.any (k == ·.1) <;> simp [push]
  · simp only [groupTurn, Maps.get_insert, Maps.get_remove h.distinct, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, List.filter_append, List.map_append]
    have hr : (Maps.remove s.1 k).1 = Maps.get s.1 k := rfl
    by_cases hk : k' == k
    · have hf : ∀ p : K × T, (k == p.1) = (k' == p.1) := fun p => (Maps.beq_congr_left hk _).symm
      simp only [hk, ↓reduceIte, Bool.or_true, hr, h.get, hf, List.filter_cons, List.filter_nil,
        List.map_cons, List.map_nil]
      split
      · simp [push]
      · rename_i ha
        have : ps.filter (fun p => k' == p.1) = [] := by
          rw [List.filter_eq_nil_iff]
          exact fun a ha' hka => ha (List.any_eq_true.2 ⟨a, ha', hka⟩)
        simp [push, this]
    · have hk' : (k' == k) = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte, Bool.or_false, h.get, List.filter_cons,
        List.filter_nil, List.map_nil, List.append_nil]

theorem groupBy_calls [LawfulMonad m] (xs : List T) (key : T → m K) :
    groupBy xs key = (fun ks =>
      let s := (ks.zip xs).foldl groupTurn (Maps.new, [])
      Maps.insertAll Maps.new (s.2.map fun k => (k, (Maps.get s.1 k).getD []))) <$>
        xs.mapM key := by
  dsimp only [groupBy]
  rw [forIn_calls key (fun s k x => groupTurn s (k, x)) (by
    intro x s; simp only [map_eq_pure_bind]
    refine bind_congr fun k => ?_
    simp only [groupTurn]
    cases Maps.contains s.1 k <;> rfl)]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  refine bind_congr fun ks => ?_
  have eta : (ks.zip xs).foldl (fun s p => groupTurn s (p.1, p.2)) (Maps.new, []) =
      (ks.zip xs).foldl groupTurn (Maps.new, []) := rfl
  rw [eta]
  generalize (ks.zip xs).foldl groupTurn (Maps.new, []) = s
  rw [forIn_fold (fun out k => pure (Maps.insert out k ((Maps.get s.1 k).getD []))) (by
    intro k out; simp)]
  simp [Maps.insertAll, List.foldl_map]

/-- `group_by(key)` gives each key the elements that have it, in order, and the keys come in
order of first appearance (std.list-functions). -/
theorem groupBy_pure [LawfulMonad m] [EquivBEq K] (xs : List T) (key : T → K) :
    groupBy xs (fun x => (pure (key x) : m K)) =
      pure { entries := (xs.map key).eraseDups.map fun k => (k, xs.filter (k == key ·)) } := by
  have run : ∀ (ps seen : List (K × T)) (s : Map K (List T) × List K), Grouped seen s.1 s.2 →
      Grouped (seen ++ ps) (ps.foldl groupTurn s).1 (ps.foldl groupTurn s).2 := by
    intro ps
    induction ps with
    | nil => intro seen s h; simpa using h
    | cons p ps ih => intro seen s h; simpa using ih _ _ (grouped_turn h p)
  have h := run ((xs.map key).zip xs) [] (Maps.new, [])
    ⟨Maps.distinct_new, rfl, by simp [Maps.new, Maps.get, Maps.find]⟩
  have hz : (xs.map key).zip xs = xs.map fun x => (key x, x) := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [groupBy_calls]
  simp only [List.mapM_pure, map_pure]
  congr 1
  rw [List.nil_append, hz] at h
  rw [hz]
  generalize (List.foldl groupTurn (Maps.new, []) (xs.map fun x => (key x, x))) = s at h
  obtain ⟨-, ho, hg⟩ := h
  have hks : (xs.map fun x => (key x, x)).map Prod.fst = xs.map key := by simp
  rw [hks] at ho
  have hd : s.2.Pairwise fun a b => (a == b) = false := ho ▸ eraseDups_pairwise _
  rw [insertAll_new (by simpa [List.pairwise_map] using hd), ho]
  simp only [Map.mk.injEq, and_true]
  refine List.map_congr_left fun k hk => ?_
  have ha : (xs.map fun x => (key x, x)).any (k == ·.1) = true := by
    have := eraseDups_subset hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
    exact List.any_eq_true.2 ⟨(key x, x), List.mem_map_of_mem (f := fun x => (key x, x)) hx, BEq.rfl⟩
  rw [hg, ha]
  simp [List.filter_map, Function.comp_def]

end

end Stilt.Library.Lists
