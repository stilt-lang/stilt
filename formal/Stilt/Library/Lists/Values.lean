import Stilt.Library.Lists.Calls

/-!
# What the list functions give, of a callback that only computes

`Calls.lean` holds of every callback. Of one that computes a value and has no effect, each
function gives the value below (std.list-functions, std.list-slicing), and one that records
its calls shows where the functions that stop do (std.callbacks).
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] [LawfulMonad m] {T U A : Type}

theorem map_pure' (f : T → U) (xs : List T) :
    map xs (fun x => (pure (f x) : m U)) = pure (xs.map f) := by simp [map_calls]

theorem filter_pure (p : T → Bool) (xs : List T) :
    filter xs (fun x => (pure (p x) : m Bool)) = pure (xs.filter p) := by
  simp [filter_calls, kept_map]

theorem filterMap_pure (f : T → Option U) (xs : List T) :
    filterMap xs (fun x => (pure (f x) : m _)) = pure (xs.filterMap f) := by
  simp [filterMap_calls, List.filterMap_map]

theorem flatMap_pure (f : T → List U) (xs : List T) :
    flatMap xs (fun x => (pure (f x) : m _)) = pure (xs.flatMap f) := by
  simp [flatMap_calls, List.flatMap_def]

theorem fold_pure (f : A → T → A) (init : A) (xs : List T) :
    fold xs init (fun a x => (pure (f a x) : m A)) = pure (xs.foldl f init) := by
  simp [fold_calls]

/-- `scan(init, f)` gives, at each index, the fold of the elements before it, so it is one
longer than the list (std.list-functions). -/
theorem scan_pure (f : A → T → A) (init : A) (xs : List T) :
    scan xs init (fun a x => (pure (f a x) : m A)) =
      pure ((List.range (xs.length + 1)).map fun i => (xs.take i).foldl f init) := by
  rw [scan_calls]
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.scanlM_cons]
    simp only [pure_bind, ih, List.length_cons]
    rw [List.range_succ_eq_map (n := xs.length + 1)]
    simp [Function.comp_def]

theorem reduce_pure (f : T → T → T) (xs : List T) :
    reduce xs (fun a x => (pure (f a x) : m T)) =
      pure (xs.head?.map fun x => xs.tail.foldl f x) := by
  cases xs <;> simp [reduce_calls]

theorem count_pure (p : T → Bool) (xs : List T) :
    count xs (fun x => (pure (p x) : m Bool)) = pure (xs.countP p : Int) := by
  simp [count_calls, List.count, List.countP_map, Function.comp_def]

theorem partition_pure (p : T → Bool) (xs : List T) :
    partition xs (fun x => (pure (p x) : m Bool)) =
      pure (xs.filter p, xs.filter fun x => !p x) := by
  have := kept_map (fun x => !p x) xs
  simp [partition_calls, kept_map, Function.comp_def, this]

theorem any_pure (p : T → Bool) (xs : List T) :
    any xs (fun x => (pure (p x) : m Bool)) = pure (xs.any p) := by
  rw [any_calls, callUntil_pure, map_pure]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo]

theorem all_pure (p : T → Bool) (xs : List T) :
    all xs (fun x => (pure (p x) : m Bool)) = pure (xs.all p) := by
  rw [all_calls, callUntil_pure, map_pure]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo]

theorem find_pure (p : T → Bool) (xs : List T) :
    find xs (fun x => (pure (p x) : m Bool)) = pure (xs.find? p) := by
  rw [find_calls, callUntil_pure, map_pure]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo, kept]

theorem findIndex_pure (p : T → Bool) (xs : List T) :
    findIndex xs (fun x => (pure (p x) : m Bool)) = pure ((xs.findIdx? p).map Int.ofNat) := by
  rw [findIndex_calls, callUntil_pure, map_pure]
  congr 2
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo, List.findIdx?_cons]

/-- `take_while(p)` gives the longest prefix whose elements satisfy `p` (std.list-slicing). -/
theorem takeWhile_pure (p : T → Bool) (xs : List T) :
    takeWhile xs (fun x => (pure (p x) : m Bool)) = pure (xs.takeWhile p) := by
  rw [takeWhile_calls, callUntil_pure, map_pure]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo, kept]

/-- `skip_while(p)` gives the rest after that prefix (std.list-slicing). -/
theorem skipWhile_pure (p : T → Bool) (xs : List T) :
    skipWhile xs (fun x => (pure (p x) : m Bool)) = pure (xs.dropWhile p) := by
  rw [skipWhile_calls, callUntil_pure, map_pure]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [upTo]

theorem generate_pure (n : Int) (f : Int → T) :
    generate n (fun i => (pure (f i) : m T)) =
      pure ((List.range n.toNat).map fun i : Nat => f (i : Int)) := by
  simp [generate_calls, Function.comp_def]

/-! ## The calls that a callback records

A function that calls its callback once on each element records the whole list, and one that
stops records the elements up to the one that decides, `upTo`. -/

theorem map_logged (f : T → U) (xs log : List T) :
    (map xs (logged f)).run log = (xs.map f, log ++ xs) := by
  rw [map_calls, mapM_logged]

theorem filter_logged (p : T → Bool) (xs log : List T) :
    (filter xs (logged p)).run log = (xs.filter p, log ++ xs) := by
  rw [filter_calls, StateT.run_map, mapM_logged]
  exact Prod.ext (kept_map p xs) rfl

theorem any_logged (p : T → Bool) (xs log : List T) :
    (any xs (logged p)).run log = (xs.any p, log ++ upTo p xs) := by
  have := congrArg Id.run (any_pure (m := Id) p xs)
  rw [any_calls, callUntil_pure] at this
  rw [any_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

theorem all_logged (p : T → Bool) (xs log : List T) :
    (all xs (logged p)).run log = (xs.all p, log ++ upTo (fun x => !p x) xs) := by
  have := congrArg Id.run (all_pure (m := Id) p xs)
  rw [all_calls, callUntil_pure] at this
  rw [all_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

theorem find_logged (p : T → Bool) (xs log : List T) :
    (find xs (logged p)).run log = (xs.find? p, log ++ upTo p xs) := by
  have := congrArg Id.run (find_pure (m := Id) p xs)
  rw [find_calls, callUntil_pure] at this
  rw [find_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

theorem findIndex_logged (p : T → Bool) (xs log : List T) :
    (findIndex xs (logged p)).run log = ((xs.findIdx? p).map Int.ofNat, log ++ upTo p xs) := by
  have := congrArg Id.run (findIndex_pure (m := Id) p xs)
  rw [findIndex_calls, callUntil_pure] at this
  rw [findIndex_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

theorem takeWhile_logged (p : T → Bool) (xs log : List T) :
    (takeWhile xs (logged p)).run log =
      (xs.takeWhile p, log ++ upTo (fun x => !p x) xs) := by
  have := congrArg Id.run (takeWhile_pure (m := Id) p xs)
  rw [takeWhile_calls, callUntil_pure] at this
  rw [takeWhile_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

theorem skipWhile_logged (p : T → Bool) (xs log : List T) :
    (skipWhile xs (logged p)).run log =
      (xs.dropWhile p, log ++ upTo (fun x => !p x) xs) := by
  have := congrArg Id.run (skipWhile_pure (m := Id) p xs)
  rw [skipWhile_calls, callUntil_pure] at this
  rw [skipWhile_calls, StateT.run_map, callUntil_logged]
  exact Prod.ext this rfl

end Stilt.Library.Lists
