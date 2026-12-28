/-!
# Iterators

What reading an iterator gives and runs. `std.view` declares the functions of `Iter<T>` as
natives, so there is no source in Stilt to follow: each definition here follows the function
that the calculus writes for it (`Stilt.Typing.Iters` and `Stilt.Typing.IterConsumers`), clause
by clause, as a function on values.

An iterator is what asking it does: it ends, or gives an element and the iterator of those after
it, and either may first call closures. The calls are kept in a list, in order, and their type is
whatever tells them apart, so a theorem about them holds of the panics and allocations that they
may be. A step that isn't in a result isn't asked for. The sources that an iterator keeps, and
the overflow of `enumerate`'s index, are left out.
-/

namespace Stilt.Library.Iterators

/-- An iterator, by what asking it does: the calls that it makes, then its end or an element. -/
inductive Iter (E T : Type) where
  | stop (calls : List E)
  | step (calls : List E) (x : T) (rest : Iter E T)

/-- A closure: the calls that it makes on a value, and its result. -/
abbrev Closure (E T U : Type) := T → List E × U

variable {E T U A : Type}

namespace Iter

/-- The elements. -/
def elems : Iter E T → List T
  | stop _ => []
  | step _ x r => x :: r.elems

/-- The calls of a consumer that asks for `n` elements, or until the iterator ends. -/
def asked : Nat → Iter E T → List E
  | 0, _ => []
  | _ + 1, stop c => c
  | n + 1, step c _ r => c ++ asked n r

/-- The calls of a consumer that reads every element. -/
def calls : Iter E T → List E
  | stop c => c
  | step c _ r => c ++ r.calls

/-- The iterator whose first request makes the calls `c` before its own. -/
def after (c : List E) : Iter E T → Iter E T
  | stop d => stop (c ++ d)
  | step d x r => step (c ++ d) x r

/-- The steps `ps`, and then the iterator `r`. -/
def glue (ps : List (List E × T)) (r : Iter E T) : Iter E T :=
  ps.foldr (fun p r => step p.1 p.2 r) r

/-! ## Makers and adapters -/

/-- `Iter.of(xs)`. -/
def of : List T → Iter E T
  | [] => stop []
  | x :: xs => step [] x (of xs)

/-- The `n` integers from `a` on. -/
def count (a : Int) : Nat → Iter E Int
  | 0 => stop []
  | n + 1 => step [] a (count (a + 1) n)

/-- `view.range(start, end)`. -/
def range (a b : Int) : Iter E Int := count a (b - a).toNat

/-- `map(f)`. -/
def map (f : Closure E T U) : Iter E T → Iter E U
  | stop c => stop c
  | step c x r => step (c ++ (f x).1) (f x).2 (map f r)

/-- `filter(keep)`. -/
def filter (keep : Closure E T Bool) : Iter E T → Iter E T
  | stop c => stop c
  | step c x r =>
    if (keep x).2 then step (c ++ (keep x).1) x (filter keep r)
    else after (c ++ (keep x).1) (filter keep r)

/-- `take(n)`. -/
def take : Int → Iter E T → Iter E T
  | n, stop c => if n ≤ 0 then stop [] else stop c
  | n, step c x r => if n ≤ 0 then stop [] else step c x (take (n - 1) r)

/-- `skip(n)`. -/
def skip : Int → Iter E T → Iter E T
  | _, stop c => stop c
  | n, step c x r => if n ≤ 0 then step c x r else after c (skip (n - 1) r)

/-- `take_while(p)`. -/
def takeWhile (p : Closure E T Bool) : Iter E T → Iter E T
  | stop c => stop c
  | step c x r =>
    if (p x).2 then step (c ++ (p x).1) x (takeWhile p r) else stop (c ++ (p x).1)

/-- `skip_while(p)`. -/
def skipWhile (p : Closure E T Bool) : Iter E T → Iter E T
  | stop c => stop c
  | step c x r =>
    if (p x).2 then after (c ++ (p x).1) (skipWhile p r) else step (c ++ (p x).1) x r

/-- `enumerate(start)`. -/
def enumerate : Int → Iter E T → Iter E (Int × T)
  | _, stop c => stop c
  | i, step c x r => step c (i, x) (enumerate (i + 1) r)

/-- `zip(other)`. -/
def zip : Iter E T → Iter E U → Iter E (T × U)
  | stop c, _ => stop c
  | step c _ _, stop d => stop (c ++ d)
  | step c x r, step d y s => step (c ++ d) (x, y) (zip r s)

/-- `chain(other)`. -/
def chain : Iter E T → Iter E T → Iter E T
  | stop c, b => after c b
  | step c x r, b => step c x (chain r b)

/-! ## The elements that an adapter gives -/

@[simp] theorem elems_after (c : List E) (it : Iter E T) : (after c it).elems = it.elems := by
  cases it <;> rfl

@[simp] theorem calls_after (c : List E) (it : Iter E T) :
    (after c it).calls = c ++ it.calls := by
  cases it <;> simp [after, calls]

theorem of_elems (xs : List T) : (of xs : Iter E T).elems = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [of, elems, ih]

/-- `view.range(start, end)` gives the integers from `start` up to but excluding `end`, in order
(views.making-iterator). -/
theorem range_elems (a b : Int) : (range a b : Iter E Int).elems =
    (List.range (b - a).toNat).map fun i => a + (i : Nat) := by
  suffices ∀ (n : Nat) (a : Int), (count a n : Iter E Int).elems =
      (List.range n).map fun i => a + (i : Nat) from this _ a
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show a :: (count (a + 1) n).elems = _
    rw [ih, show a + ((0 : Nat) : Int) = a by simp]
    exact congrArg _ (List.map_congr_left fun i _ => by simp only [Function.comp]; omega)

theorem map_elems (f : Closure E T U) (it : Iter E T) :
    (map f it).elems = it.elems.map fun x => (f x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => simp [map, elems, ih]

theorem filter_elems (keep : Closure E T Bool) (it : Iter E T) :
    (filter keep it).elems = it.elems.filter fun x => (keep x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (keep x).2 <;> simp [filter, elems, ih, h]

/-- A negative count is 0: `take(n)` gives the first `n` elements, or none (views.laziness). -/
theorem take_elems (n : Int) (it : Iter E T) : (take n it).elems = it.elems.take n.toNat := by
  induction it generalizing n with
  | stop c => unfold take; split <;> simp [elems]
  | step c x r ih =>
    unfold take
    split
    · next h => simp [elems, Int.toNat_of_nonpos h]
    · next h =>
      rw [show n.toNat = (n - 1).toNat + 1 by omega]
      simp [elems, ih]

/-- A negative count is 0: `skip(n)` drops the first `n` elements, or none (views.laziness). -/
theorem skip_elems (n : Int) (it : Iter E T) : (skip n it).elems = it.elems.drop n.toNat := by
  induction it generalizing n with
  | stop c => simp [skip, elems]
  | step c x r ih =>
    unfold skip
    split
    · next h => simp [Int.toNat_of_nonpos h]
    · next h =>
      rw [elems_after, ih, show n.toNat = (n - 1).toNat + 1 by omega]
      simp [elems]

theorem takeWhile_elems (p : Closure E T Bool) (it : Iter E T) :
    (takeWhile p it).elems = it.elems.takeWhile fun x => (p x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (p x).2 <;> simp [takeWhile, elems, ih, h]

theorem skipWhile_elems (p : Closure E T Bool) (it : Iter E T) :
    (skipWhile p it).elems = it.elems.dropWhile fun x => (p x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (p x).2 <;> simp [skipWhile, elems, ih, h]

theorem enumerate_elems (i : Int) (it : Iter E T) (k : Nat) :
    (enumerate i it).elems[k]? = it.elems[k]?.map fun x => (i + k, x) := by
  induction it generalizing i k with
  | stop c => simp [enumerate, elems]
  | step c x r ih =>
    cases k with
    | zero => simp [enumerate, elems]
    | succ k =>
      simp only [enumerate, elems, List.getElem?_cons_succ, ih]
      rw [show i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) by omega]

theorem zip_elems (a : Iter E T) (b : Iter E U) : (zip a b).elems = a.elems.zip b.elems := by
  induction a generalizing b with
  | stop c => simp [zip, elems]
  | step c x r ih => cases b <;> simp [zip, elems, ih]

theorem chain_elems (a b : Iter E T) : (chain a b).elems = a.elems ++ b.elems := by
  induction a with
  | stop c => simp [chain, elems]
  | step c x r ih => simp [chain, elems, ih]

/-! ## What an adapter asks for -/

/-- `take(n)` runs what asking its source for `n` elements runs, and nothing after the `n`th. With
`n` at most 0 it runs nothing (views.laziness). -/
theorem take_calls (n : Int) (it : Iter E T) : (take n it).calls = it.asked n.toNat := by
  induction it generalizing n with
  | stop c =>
    unfold take
    split
    · next h => rw [Int.toNat_of_nonpos h]; rfl
    · next h => rw [show n.toNat = (n - 1).toNat + 1 by omega]; rfl
  | step c x r ih =>
    unfold take
    split
    · next h => rw [Int.toNat_of_nonpos h]; rfl
    · next h =>
      rw [show n.toNat = (n - 1).toNat + 1 by omega]
      show c ++ (take (n - 1) r).calls = c ++ _
      rw [ih]

/-- `skip(n)` asks for the elements that it drops (views.laziness). -/
theorem skip_calls (n : Int) (it : Iter E T) : (skip n it).calls = it.calls := by
  induction it generalizing n with
  | stop c => rfl
  | step c x r ih => unfold skip; split <;> simp [calls, ih]

/-- `take_while(p)` asks for nothing after the first element that `p` rejects: what comes after
it changes neither what it gives nor what it runs (views.laziness). -/
theorem takeWhile_stops (p : Closure E T Bool) (ps : List (List E × T)) {c : List E} {x : T}
    (hx : (p x).2 = false) (r r' : Iter E T) :
    takeWhile p (glue ps (step c x r)) = takeWhile p (glue ps (step c x r')) := by
  induction ps with
  | nil => simp [glue, takeWhile, hx]
  | cons q ps ih =>
    show takeWhile p (step q.1 q.2 (glue ps _)) = takeWhile p (step q.1 q.2 (glue ps _))
    unfold takeWhile; rw [ih]

/-- `zip` ends with the first that ends. When that is `self`, `other` is asked for no more
elements than `self` gave (views.laziness). -/
theorem zip_stops_left (a : Iter E T) (qs : List (List E × U)) (h : qs.length = a.elems.length)
    (r r' : Iter E U) : zip a (glue qs r) = zip a (glue qs r') := by
  induction a generalizing qs with
  | stop c => rfl
  | step c x s ih =>
    cases qs with
    | nil => simp [elems] at h
    | cons q qs =>
      show step _ _ (zip s (glue qs r)) = step _ _ (zip s (glue qs r'))
      rw [ih qs (by simpa [elems] using h)]

/-- When `other` ends first, `self` is asked for one element more than `other` gave, since it is
asked before it (views.laziness). -/
theorem zip_stops_right (b : Iter E U) (ps : List (List E × T))
    (h : ps.length = b.elems.length + 1) (r r' : Iter E T) :
    zip (glue ps r) b = zip (glue ps r') b := by
  induction b generalizing ps with
  | stop c =>
    cases ps with
    | nil => simp at h
    | cons p ps => rfl
  | step c y s ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      show step _ _ (zip (glue ps r) s) = step _ _ (zip (glue ps r') s)
      rw [ih ps (by simpa [elems] using h)]

/-- `chain` asks `other` once `self` ends (views.laziness). -/
theorem chain_calls (a b : Iter E T) : (chain a b).calls = a.calls ++ b.calls := by
  induction a with
  | stop c => simp [chain, calls]
  | step c x r ih => simp [chain, calls, ih]

/-- An element passes through both adapters before the next is asked for: one `map` with both
closures runs the same calls in the same order (views.laziness). -/
theorem map_map (f : Closure E T U) (g : Closure E U A) (it : Iter E T) :
    map g (map f it) = map (fun x => ((f x).1 ++ (g (f x).2).1, (g (f x).2).2)) it := by
  induction it with
  | stop c => rfl
  | step c x r ih => simp [map, ih]

/-! ## Consumers -/

/-- The calls `c`, then those of a result. -/
def and' (c : List E) (r : List E × A) : List E × A := (c ++ r.1, r.2)

/-- `fold(init, f)`. -/
def fold (f : A → T → List E × A) : A → Iter E T → List E × A
  | a, stop c => (c, a)
  | a, step c x r => and' (c ++ (f a x).1) (fold f (f a x).2 r)

/-- `find(p)`. -/
def find (p : Closure E T Bool) : Iter E T → List E × Option T
  | stop c => (c, none)
  | step c x r => if (p x).2 then (c ++ (p x).1, some x) else and' (c ++ (p x).1) (find p r)

/-- `any(p)`. -/
def any (p : Closure E T Bool) : Iter E T → List E × Bool
  | stop c => (c, false)
  | step c x r => if (p x).2 then (c ++ (p x).1, true) else and' (c ++ (p x).1) (any p r)

/-- `all(p)`. -/
def all (p : Closure E T Bool) : Iter E T → List E × Bool
  | stop c => (c, true)
  | step c x r => if (p x).2 then and' (c ++ (p x).1) (all p r) else (c ++ (p x).1, false)

/-- The loop of `nth`, whose index counts down. -/
def nthFrom : Nat → Iter E T → List E × Option T
  | _, stop c => (c, none)
  | 0, step c x _ => (c, some x)
  | n + 1, step c _ r => and' c (nthFrom n r)

/-- `nth(n)`. -/
def nth (n : Int) (it : Iter E T) : List E × Option T :=
  if n < 0 then ([], none) else nthFrom n.toNat it

/-- The loop of `max` and `min`: `better(best, x)` says whether `x` takes the place of the best. -/
def best (better : T → T → Bool) : T → List T → T
  | b, [] => b
  | b, x :: xs => best better (if better b x then x else b) xs

/-- `fold` calls `f` on the value so far and each element in turn, and each call comes after
those that gave its element (views.consumers). -/
theorem fold_eq (f : A → T → List E × A) (a : A) (it : Iter E T) :
    (fold f a it).2 = it.elems.foldl (fun a x => (f a x).2) a := by
  induction it generalizing a with
  | stop c => rfl
  | step c x r ih => simp [fold, and', elems, ih]

theorem find_eq (p : Closure E T Bool) (it : Iter E T) :
    (find p it).2 = it.elems.find? fun x => (p x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (p x).2 <;> simp [find, and', elems, ih, h]

theorem any_eq (p : Closure E T Bool) (it : Iter E T) :
    (any p it).2 = it.elems.any fun x => (p x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (p x).2 <;> simp [any, and', elems, ih, h]

theorem all_eq (p : Closure E T Bool) (it : Iter E T) :
    (all p it).2 = it.elems.all fun x => (p x).2 := by
  induction it with
  | stop c => rfl
  | step c x r ih => cases h : (p x).2 <;> simp [all, and', elems, ih, h]

/-- `find`, `any` and `all` stop at the first element that decides them: what comes after it
changes neither their result nor what they run (views.consumers). -/
theorem decided_stops (p : Closure E T Bool) (ps : List (List E × T)) (c : List E) (x : T)
    (r r' : Iter E T) :
    ((p x).2 = true → find p (glue ps (step c x r)) = find p (glue ps (step c x r')) ∧
      any p (glue ps (step c x r)) = any p (glue ps (step c x r'))) ∧
    ((p x).2 = false → all p (glue ps (step c x r)) = all p (glue ps (step c x r'))) := by
  induction ps with
  | nil => exact ⟨fun h => by simp [glue, find, any, h], fun h => by simp [glue, all, h]⟩
  | cons q ps ih =>
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
    · show find p (step q.1 q.2 (glue ps _)) = find p (step q.1 q.2 (glue ps _))
      unfold find; rw [(ih.1 h).1]
    · show any p (step q.1 q.2 (glue ps _)) = any p (step q.1 q.2 (glue ps _))
      unfold any; rw [(ih.1 h).2]
    · show all p (step q.1 q.2 (glue ps _)) = all p (step q.1 q.2 (glue ps _))
      unfold all; rw [ih.2 h]

/-- `nth(n)` gives the element at `n`, and asks for that one and those before it. With a negative
`n` it gives `None` and reads no element (views.consumers). -/
theorem nth_eq (n : Int) (it : Iter E T) : nth n it =
    if n < 0 then ([], none) else (it.asked (n.toNat + 1), it.elems[n.toNat]?) := by
  have from_ : ∀ (k : Nat) (it : Iter E T),
      nthFrom k it = (it.asked (k + 1), it.elems[k]?) := by
    intro k it
    induction it generalizing k with
    | stop c => cases k <;> simp [nthFrom, asked, elems]
    | step c x r ih =>
      cases k with
      | zero => simp [nthFrom, asked, elems]
      | succ k => simp only [nthFrom, ih, and']; rfl
  unfold nth; rw [from_]

/-- `max` gives the greatest element and `min` the least, the first of equal ones: those before
the result are worse, and none after it is better, for a `better` that orders the elements as
`Ord` does (views.consumers). -/
theorem best_first {better : T → T → Bool}
    (trans : ∀ a b c, better a b = true → better b c = true → better a c = true)
    (weak : ∀ a b c, better a b = false → better a c = true → better b c = true)
    (b : T) (xs : List T) : ∃ pre post, b :: xs = pre ++ best better b xs :: post ∧
      (∀ y ∈ pre, better y (best better b xs) = true) ∧
      ∀ y ∈ post, better (best better b xs) y = false := by
  induction xs generalizing b with
  | nil => exact ⟨[], [], rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons x xs ih =>
    unfold best
    cases hb : better b x with
    | true =>
      obtain ⟨pre, post, h, h1, h2⟩ := ih x
      rw [ite_eq_left rfl]
      generalize best better x xs = m at h h1 h2 ⊢
      refine ⟨b :: pre, post, by simp [h], fun y hy => ?_, h2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · cases pre with
        | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact hb
        | cons z pre =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          exact trans _ _ _ hb (h1 _ (by simp))
      · exact h1 y hy
    | false =>
      obtain ⟨pre, post, h, h1, h2⟩ := ih b
      rw [ite_eq_right (by simp)]
      generalize best better b xs = m at h h1 h2 ⊢
      cases pre with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        refine ⟨[], x :: xs, rfl, fun _ h => (by cases h), ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h2 y hy
      | cons z pre =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        refine ⟨b :: x :: pre, post, rfl, fun y hy => ?_, h2⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h1 _ (by simp)
        rcases List.mem_cons.1 hy with rfl | hy
        · exact weak _ _ _ hb (h1 _ (by simp))
        · exact h1 y (by simp [hy])

/-! ## Examples

`says` makes a closure that records each of its calls as a text. -/

def says (name : String) (f : Int → A) : Closure String Int A := fun x => ([s!"{name} {x}"], f x)

def numbers : Iter String Int := of [1, 2, 3, 4]

#guard (map (says "map" (· * 10)) (filter (says "keep" (· % 2 == 0)) numbers)).calls =
  ["keep 1", "keep 2", "map 2", "keep 3", "keep 4", "map 4"]
#guard (take 1 (map (says "map" id) numbers)).calls = ["map 1"]
#guard (take (-3) (map (says "map" id) numbers)).calls = []
#guard (skip (-3) numbers).elems = [1, 2, 3, 4]
#guard (skip 2 (map (says "map" id) numbers)).calls = ["map 1", "map 2", "map 3", "map 4"]
#guard (takeWhile (says "p" (· < 2)) numbers).calls = ["p 1", "p 2"]
#guard find (says "p" (· == 2)) numbers = (["p 1", "p 2"], some 2)
#guard nth (-1) (map (says "map" id) numbers) = ([], none)
#guard (range 3 1 : Iter String Int).elems = []
#guard (zip (map (says "a" id) numbers) (map (says "b" id) (of [7]))).calls = ["a 1", "b 7", "a 2"]

end Iter

end Stilt.Library.Iterators
