import Stilt.Library.Base

/-!
# The loops of the library

Most functions of `std/` that take a callback are one `for` loop. Three equations read every
such loop as calls in order:

* `forIn_calls`: a loop that calls its callback once on each element, whatever it does with
  the result, is `mapM`, the calls from the first element to the last, then a pure fold over
  their results;
* `forIn_fold`: a loop whose callback takes the value so far is `foldlM`;
* `forIn_until`: a loop that stops is `callUntil`, the calls up to the first that decides.

`mapM_logged` and `callUntil_logged` say on which elements each calls, by a callback that
records them.
-/

namespace Stilt.Library

variable {m : Type → Type} [Monad m] {T U S K : Type}

/-- Calls `f` on the elements in order, up to the first whose result `stop` accepts, and gives
the results of the calls. -/
def callUntil (stop : U → Bool) (f : T → m U) : List T → m (List U)
  | [] => pure []
  | x :: xs => do
    let u ← f x
    if stop u then pure [u] else (u :: ·) <$> callUntil stop f xs

/-- The elements up to the first that `p` accepts, that one included. -/
def upTo (p : T → Bool) : List T → List T
  | [] => []
  | x :: xs => if p x then [x] else x :: upTo p xs

/-- A callback that records the elements it is called on, in the order of the calls. -/
def logged (f : T → U) (x : T) : StateM (List T) U := do
  modify (· ++ [x])
  pure (f x)

section
variable [LawfulMonad m]

theorem forIn_calls (f : T → m K) (g : S → K → T → S) {b : T → S → m (ForInStep S)}
    (h : ∀ x s, b x s = (fun k => .yield (g s k x)) <$> f x) (xs : List T) (s : S) :
    forIn xs s b =
      (fun ks => (ks.zip xs).foldl (fun s p => g s p.1 p.2) s) <$> xs.mapM f := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [List.forIn_cons, h, ih, List.mapM_cons]

/-- The results of the calls are as many as the elements, so what is made of them matters only
for lists of that length. -/
theorem map_mapM_congr {f : T → m K} {xs : List T} {g g' : List K → S}
    (h : ∀ ks : List K, ks.length = xs.length → g ks = g' ks) :
    g <$> xs.mapM f = g' <$> xs.mapM f := by
  induction xs generalizing g g' with
  | nil => simp [h [] rfl]
  | cons x xs ih =>
    simp only [List.mapM_cons, map_bind, map_pure]
    refine bind_congr fun k => ?_
    have := ih (g := fun ks => g (k :: ks)) (g' := fun ks => g' (k :: ks))
      fun ks hk => h _ (by simp [hk])
    simpa only [map_eq_pure_bind] using this

/-- A loop that appends what each call gives. -/
theorem forIn_append (f : T → m K) (g : K → List U) {b : T → List U → m (ForInStep (List U))}
    (h : ∀ x s, b x s = (fun k => .yield (s ++ g k)) <$> f x) (xs : List T) (s : List U) :
    forIn xs s b = (fun ks => s ++ ks.flatMap g) <$> xs.mapM f := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [List.forIn_cons, h, ih, List.mapM_cons]

theorem forIn_fold (f : S → T → m S) {b : T → S → m (ForInStep S)}
    (h : ∀ x s, b x s = .yield <$> f s x) (xs : List T) (s : S) :
    forIn xs s b = xs.foldlM f s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [List.forIn_cons, h, ih]

/-- `g` is what a call that doesn't stop the loop makes of the state, and `e` what the call
that stops it does. -/
theorem forIn_until (stop : K → Bool) (f : T → m K) (g : S → K → T → S) (e : S → K → T → S)
    {b : T → S → m (ForInStep S)}
    (h : ∀ x s, b x s =
      (fun k => if stop k then .done (e s k x) else .yield (g s k x)) <$> f x)
    (xs : List T) (s : S) :
    forIn xs s b =
      (fun ks => (ks.zip xs).foldl (fun s p => if stop p.1 then e s p.1 p.2 else g s p.1 p.2) s)
        <$> callUntil stop f xs := by
  induction xs generalizing s with
  | nil => simp [callUntil]
  | cons x xs ih =>
    simp only [List.forIn_cons, h, callUntil, map_bind, bind_map_left]
    refine bind_congr fun k => ?_
    cases hk : stop k <;> simp [ih, hk]

end

theorem mapM_logged (f : T → U) (xs log : List T) :
    (xs.mapM (logged f)).run log = (xs.map f, log ++ xs) := by
  induction xs generalizing log with
  | nil => simp; rfl
  | cons x xs ih =>
    have := ih (log ++ [x])
    simp only [List.mapM_cons, StateT.run_bind, logged, StateT.run_modify, StateT.run_pure] at *
    simp only [pure_bind, this, List.append_assoc, List.singleton_append]
    rfl

theorem callUntil_logged (stop : U → Bool) (f : T → U) (xs log : List T) :
    (callUntil stop (logged f) xs).run log =
      ((upTo (fun x => stop (f x)) xs).map f, log ++ upTo (fun x => stop (f x)) xs) := by
  induction xs generalizing log with
  | nil => simp [callUntil, upTo]; rfl
  | cons x xs ih =>
    have := ih (log ++ [x])
    cases h : stop (f x) <;>
      simp only [callUntil, StateT.run_bind, logged, StateT.run_modify, StateT.run_pure,
        pure_bind, h, upTo, StateT.run_map, Bool.false_eq_true, ↓reduceIte] at *
    · rw [this]; simp [Functor.map]
    · simp [Pure.pure]

/-! ## Callbacks that raise

`ExceptT E (StateM S)` is a function that may raise an `E` and changes a variable of type `S`,
which keeps what it held when a raise passes. -/

section
variable {E A B : Type}

theorem raise_bind (x : ExceptT E (StateM S) A) (f : A → ExceptT E (StateM S) B) (s : S) :
    Id.run ((x >>= f).run.run s) = match Id.run (x.run.run s) with
      | (.ok a, s') => Id.run ((f a).run.run s')
      | (.error e, s') => (.error e, s') := by
  show Id.run (StateT.bind x.run (ExceptT.bindCont f) s) = _
  simp only [StateT.bind, StateT.run, Id.run, bind]
  rcases (x.run s : Except E A × S) with ⟨r, s'⟩
  cases r <;> rfl

/-- A callback that may raise, called on each element, raises at its first raise. -/
theorem mapM_raises (f : T → Except E U) (xs : List T) (s : S) :
    Id.run ((xs.mapM fun x => (ExceptT.mk (pure (f x)) : ExceptT E (StateM S) U)).run.run s) =
      (xs.mapM f, s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, raise_bind]
    cases hx : f x with
    | error e => simp only [bind, Except.bind]; rfl
    | ok u =>
      have : Id.run ((ExceptT.mk (pure (.ok u)) : ExceptT E (StateM S) U).run.run s) = (.ok u, s) := rfl
      simp only [this, raise_bind, ih]
      cases xs.mapM f <;> rfl

end

theorem mapM_pure_id (f : T → U) (xs : List T) :
    Id.run (xs.mapM fun x => pure (f x)) = xs.map f := by simp

theorem callUntil_pure [LawfulMonad m] (stop : U → Bool) (f : T → U) (xs : List T) :
    callUntil stop (fun x => (pure (f x) : m U)) xs =
      pure ((upTo (fun x => stop (f x)) xs).map f) := by
  induction xs with
  | nil => simp [callUntil, upTo]
  | cons x xs ih => cases h : stop (f x) <;> simp [callUntil, upTo, h, ih]

/-- `upTo p` is the elements that `p` rejects, then the first that it accepts. -/
theorem upTo_eq (p : T → Bool) (xs : List T) :
    upTo p xs = xs.takeWhile (fun x => !p x) ++ (xs.find? p).toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [upTo, h, ih]

theorem upTo_prefix (p : T → Bool) (xs : List T) : upTo p xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    unfold upTo
    split
    · exact ⟨xs, rfl⟩
    · exact List.cons_prefix_cons.2 ⟨rfl, ih⟩

end Stilt.Library
