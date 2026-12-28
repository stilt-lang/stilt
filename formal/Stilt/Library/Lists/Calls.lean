import Stilt.Library.Lists.Source

/-!
# On which elements, and in which order, the list functions call their callbacks

Each theorem holds of every callback, whatever its effects: a function's run is the run of
its calls, `xs.mapM f` for one call on each element from the first to the last and
`callUntil` for the calls up to the first that decides, then a pure function of their
results (std.callbacks). So a callback that raises ends the function at that call, and what
the calls before it wrote stays written.
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] [LawfulMonad m] {T U A K : Type}

/-- One turn of a loop: it calls the callback, then goes by its result. -/
scoped macro "turn" : tactic =>
  `(tactic| (intro x s; first | rfl | (
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]; refine bind_congr fun k => ?_
      first | rfl | (cases k <;> rfl) | (cases k <;> simp [push]))))

theorem push_eq (xs ys : List T) (x : T) : push xs x ++ ys = xs ++ x :: ys := by simp [push]

/-- The elements whose calls gave `true`. -/
def kept (bs : List Bool) (xs : List T) : List T := ((bs.zip xs).filter Prod.fst).map Prod.snd

theorem foldl_kept (ps : List (Bool × T)) (s : List T) :
    ps.foldl (fun s p => if p.1 then push s p.2 else s) s =
      s ++ (ps.filter Prod.fst).map Prod.snd := by
  simp only [push]
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih => obtain ⟨b, x⟩ := p; cases b <;> simp [ih]

theorem kept_map (p : T → Bool) (xs : List T) : kept (xs.map p) xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold kept at *; cases h : p x <;> simp [h, ih]

/-- `map` calls `f` on each element in order, and gives the results in that order
(std.callbacks).

Missing from std.callbacks: that `sorted_by` and its kin call `key` once per element before they
sort, and that a callback is a non-escaping parameter. -/
theorem map_calls (xs : List T) (f : T → m U) : map xs f = xs.mapM f := by
  dsimp only [map]
  rw [forIn_append f (fun k => [k]) (by turn)]
  simp [List.flatMap_singleton']

/-- `filter` calls `keep` on each element in order (std.callbacks). -/
theorem filter_calls (xs : List T) (keep : T → m Bool) :
    filter xs keep = (kept · xs) <$> xs.mapM keep := by
  dsimp only [filter]
  rw [forIn_calls keep (fun s k x => if k then push s x else s) (by turn)]
  simp [foldl_kept, kept]

/-- `filter_map` calls `f` on each element in order, and gives the values of the `Some`s, in
order (std.list-functions). -/
theorem filterMap_calls (xs : List T) (f : T → m (Option U)) :
    filterMap xs f = (·.filterMap id) <$> xs.mapM f := by
  dsimp only [filterMap]
  rw [forIn_append f Option.toList (by turn)]
  have h (ks : List (Option U)) : ks.flatMap Option.toList = ks.filterMap id := by
    induction ks with
    | nil => rfl
    | cons k ks ih => cases k <;> simp_all
  simp [h]

/-- `flat_map` calls `f` on each element in order (std.callbacks). -/
theorem flatMap_calls (xs : List T) (f : T → m (List U)) :
    flatMap xs f = List.flatten <$> xs.mapM f := by
  have inner : ∀ (ys s : List U), (forIn ys s fun y (r : List U) =>
      (pure (.yield (push r y)) : m _)) = pure (s ++ ys) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => intro s; simp only [List.forIn_cons, pure_bind, ih]; simp [push]
  dsimp only [flatMap]
  rw [forIn_append f id (by intro x s; simp [inner])]
  simp

/-- `fold` calls `f` on the value so far and each element in order (std.callbacks). -/
theorem fold_calls (xs : List T) (init : A) (f : A → T → m A) :
    fold xs init f = xs.foldlM f init := by
  dsimp only [fold]
  rw [forIn_fold f (by intro x s; simp)]
  simp

/-- `scan` calls `f` as `fold` does, and gives `init`, then the value after each call
(std.list-functions). -/
theorem scan_calls (xs : List T) (init : A) (f : A → T → m A) :
    scan xs init f = xs.scanlM f init := by
  dsimp only [scan]
  have h : ∀ (xs : List T) (a : A) (out : List A),
      (forIn xs (a, push out a) fun x (s : A × List A) => do
        let a ← f s.1 x
        pure (.yield (a, push s.2 a))) >>= (fun s => pure s.2) =
      (out ++ ·) <$> xs.scanlM f a := by
    intro xs
    induction xs with
    | nil => intro a out; simp [push]
    | cons x xs ih =>
      intro a out
      simp only [List.forIn_cons, bind_assoc, pure_bind, ih, List.scanlM_cons]
      simp [push]
  simpa [push] using h xs init []

theorem reduce_loop {f : T → T → m T} {b : T → Option T → m (ForInStep (Option T))}
    (h : ∀ x a, b x (some a) = (fun a => .yield (some a)) <$> f a x) (xs : List T) (a : T) :
    forIn xs (some a) b = some <$> xs.foldlM f a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.forIn_cons, h, bind_map_left, ih]; simp

/-- `reduce` gives `None` for an empty list, and otherwise folds the other elements onto the
first, so it calls `f` once per element after the first (std.list-functions). -/
theorem reduce_calls (xs : List T) (f : T → T → m T) :
    reduce xs f = match xs with
      | [] => pure none
      | x :: xs => some <$> xs.foldlM f x := by
  cases xs with
  | nil => simp [reduce]
  | cons x xs =>
    simp only [reduce, List.forIn_cons, pure_bind]
    rw [reduce_loop (f := f) (by intro x a; simp)]
    simp

/-- `any` stops at the first element for which `p` gives `true` (std.callbacks). -/
theorem any_calls (xs : List T) (p : T → m Bool) :
    any xs p = (·.any id) <$> callUntil id p xs := by
  induction xs with
  | nil => simp [any, callUntil]
  | cons x xs ih =>
    simp only [any, List.forIn_cons, callUntil, map_bind, bind_assoc] at *
    refine bind_congr fun k => ?_
    cases k <;> simp_all

/-- `all` stops at the first element for which `p` gives `false` (std.callbacks). -/
theorem all_calls (xs : List T) (p : T → m Bool) :
    all xs p = (·.all id) <$> callUntil (!·) p xs := by
  induction xs with
  | nil => simp [all, callUntil]
  | cons x xs ih =>
    simp only [all, List.forIn_cons, callUntil, map_bind, bind_assoc] at *
    refine bind_congr fun k => ?_
    cases k <;> simp_all

/-- `find` stops at the first element for which `p` gives `true`, and gives it (std.callbacks). -/
theorem find_calls (xs : List T) (p : T → m Bool) :
    find xs p = (fun bs => (kept bs xs).head?) <$> callUntil id p xs := by
  induction xs with
  | nil => simp [find, callUntil, kept]
  | cons x xs ih =>
    simp only [find, List.forIn_cons, callUntil, map_bind, bind_assoc] at *
    refine bind_congr fun k => ?_
    cases k <;> simp_all [kept]

theorem findIndex_loop {p : T → m Bool}
    {b : T → Option (Option Int) × Int → m (ForInStep (Option (Option Int) × Int))}
    {e : Option (Option Int) × Int → m (Option Int)}
    (h : ∀ x i, b x (none, i) = (fun k : Bool =>
      if k then .done (some (some i), i) else .yield (none, i + 1)) <$> p x)
    (h1 : ∀ r i, e (some r, i) = pure r) (h2 : ∀ i, e (none, i) = pure none)
    (xs : List T) (i : Int) :
    forIn xs (none, i) b >>= e =
      (fun bs => (bs.findIdx? id).map fun j : Nat => i + (j : Int)) <$> callUntil id p xs := by
  induction xs generalizing i with
  | nil => simp [callUntil, h2]
  | cons x xs ih =>
    simp only [List.forIn_cons, h, callUntil, map_bind, bind_map_left, bind_assoc]
    refine bind_congr fun k => ?_
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, id, Functor.map_map]
      refine congrArg (fun g : List Bool → Option Int => g <$> callUntil id p xs) (funext fun bs => ?_)
      rw [List.findIdx?_cons]
      cases bs.findIdx? id with
      | none => rfl
      | some j => simp; omega
    · simp [h1]

/-- `find_index` stops at the first element for which `p` gives `true`, and gives its index
(std.callbacks). -/
theorem findIndex_calls (xs : List T) (p : T → m Bool) :
    findIndex xs p = (fun bs => (bs.findIdx? id).map Int.ofNat) <$> callUntil id p xs := by
  dsimp only [findIndex]
  rw [findIndex_loop (p := p) (by turn) (by intro r i; rfl) (by intro i; rfl)]
  refine congrArg (fun g : List Bool → Option Int => g <$> callUntil id p xs) (funext fun bs => ?_)
  cases bs.findIdx? id <;> simp

/-- `count` calls `p` on each element in order, and gives how many calls gave `true`
(std.callbacks). -/
theorem count_calls (xs : List T) (p : T → m Bool) :
    count xs p = (fun bs => (bs.count true : Int)) <$> xs.mapM p := by
  dsimp only [count]
  have h : ∀ (xs : List T) (n : Int),
      (forIn xs n fun x (n : Int) => do
        let b ← p x
        if b = true then pure (.yield (n + 1)) else pure (.yield n)) =
      (fun bs => n + (bs.count true : Int)) <$> xs.mapM p := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro n
      simp only [List.forIn_cons, List.mapM_cons, map_bind, bind_assoc]
      refine bind_congr fun k => ?_
      cases k
      · simp [ih]
      · simp only [↓reduceIte, pure_bind, ih, map_pure, bind_pure_comp]
        refine congrArg (· <$> _) (funext fun bs => ?_)
        simp only [List.count_cons_self, Int.natCast_add]; omega
  simpa using h xs 0

/-- `partition` calls `p` on each element in order, and gives the elements for which it gave
`true`, and those for which it gave `false` (std.callbacks). -/
theorem partition_calls (xs : List T) (p : T → m Bool) :
    partition xs p = (fun bs => (kept bs xs, kept (bs.map (!·)) xs)) <$> xs.mapM p := by
  dsimp only [partition]
  rw [forIn_calls p (fun s k x => if k then (push s.1 x, s.2) else (s.1, push s.2 x)) (by turn)]
  have h : ∀ (ps : List (Bool × T)) (s : List T × List T),
      ps.foldl (fun s p => if p.1 then (push s.1 p.2, s.2) else (s.1, push s.2 p.2)) s =
        (s.1 ++ (ps.filter Prod.fst).map Prod.snd,
          s.2 ++ (ps.filter fun p => !p.1).map Prod.snd) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro s; obtain ⟨b, x⟩ := p; cases b <;> simp [ih, push_eq]
  simp [h, kept, List.zip_map_left, List.filter_map, Function.comp_def]

/-- `take_while` stops at the first element for which `p` gives `false` (std.callbacks). -/
theorem takeWhile_calls (xs : List T) (p : T → m Bool) :
    takeWhile xs p = (kept · xs) <$> callUntil (!·) p xs := by
  dsimp only [takeWhile]
  rw [forIn_until (!·) p (fun s _ x => push s x) (fun s _ _ => s) (by turn)]
  have h : ∀ (ps : List (Bool × T)) (s : List T),
      ps.foldl (fun s p => if p.1 = false then s else push s p.2) s =
        s ++ (ps.filter Prod.fst).map Prod.snd := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro s; obtain ⟨b, x⟩ := p; cases b <;> simp [ih, push_eq]
  simp [h, kept]

theorem skipWhile_rest {b : T → List T × Bool → m (ForInStep (List T × Bool))}
    (h : ∀ x out, b x (out, false) = pure (.yield (push out x, false))) (xs out : List T) :
    forIn xs (out, false) b = pure (out ++ xs, false) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => simp only [List.forIn_cons, h, pure_bind, ih, push_eq]

theorem skipWhile_loop {p : T → m Bool} {b : T → List T × Bool → m (ForInStep (List T × Bool))}
    (h : ∀ x out, b x (out, false) = pure (.yield (push out x, false)))
    (h' : ∀ x, b x ([], true) = (fun k : Bool =>
      .yield (if k then ([], true) else ([x], false))) <$> p x) (xs : List T) :
    (forIn xs ([], true) b >>= fun s => pure s.1) =
      (fun bs => xs.drop (bs.count true)) <$> callUntil (!·) p xs := by
  induction xs with
  | nil => simp [callUntil]
  | cons x xs ih =>
    simp only [List.forIn_cons, h', callUntil, map_bind, bind_map_left, bind_assoc]
    refine bind_congr fun k => ?_
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, skipWhile_rest h]; simp
    · simp only [↓reduceIte, ih]; simp

/-- `skip_while` calls `p` up to the first element for which it gives `false`, and gives that
element and those after it (std.callbacks). -/
theorem skipWhile_calls (xs : List T) (p : T → m Bool) :
    skipWhile xs p = (fun bs => xs.drop (bs.count true)) <$> callUntil (!·) p xs := by
  dsimp only [skipWhile]
  exact skipWhile_loop (p := p) (by intro x out; simp) (by
    intro x; simp only [↓reduceIte, map_eq_pure_bind]
    refine bind_congr fun k => ?_
    cases k <;> simp [push]) xs

/-- `List.generate(n, f)` calls `f(0)` to `f(n - 1)` in order, and nothing when `n <= 0`
(std.list-functions). -/
theorem generate_calls (n : Int) (f : Int → m T) :
    generate n f = ((List.range n.toNat).map Int.ofNat).mapM f := by
  dsimp only [generate]
  rw [forIn_append (fun i : Nat => f i) (fun k => [k]) (by turn)]
  simp [List.flatMap_singleton', List.mapM_map, Function.comp_def]

end Stilt.Library.Lists
