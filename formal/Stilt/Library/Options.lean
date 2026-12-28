import Stilt.Library.Loops

/-!
# `Option`, `Result` and `Ordering`

Their functions that loop, call a callback or may panic (std.option-result-and-ordering,
std.option-result-functions). A `Result<T, E>` is Lean's `Except E T`, an `Ok` its `ok`. The
other methods are one `match` each, whose arms are their paragraph.
-/

namespace Stilt.Library

open Lists (push)

variable {m : Type → Type} [Monad m] {T U E : Type}

namespace Options

/-- `opt.unwrap()`. -/
def unwrap (o : Option T) : Except Panic T :=
  match o with
  | some x => .ok x
  | none => .error ⟨.unwrap, some "called `unwrap` on `None`"⟩

/-- `opt.expect(msg)`. -/
def expect (o : Option T) (msg : String) : Except Panic T :=
  match o with
  | some x => .ok x
  | none => .error ⟨.unwrap, some msg⟩

/-- `opt.filter(keep)`. -/
def filter (o : Option T) (keep : T → m Bool) : m (Option T) :=
  match o with
  | some x => do if ← keep x then pure (some x) else pure none
  | none => pure none

/-- `opt.is_some_and(p)`. -/
def isSomeAnd (o : Option T) (p : T → m Bool) : m Bool :=
  match o with
  | some x => p x
  | none => pure false

/-- `Option.all(options)`. -/
def all (options : List (Option T)) : Option (List T) := Id.run do
  let mut out := []
  for o in options do
    let some x := o | return none
    out := push out x
  return some out

/-- `unwrap()` and `expect(msg)` give the value of a `Some`, and panic with the kind `unwrap`
exactly on a `None`, `expect` with the detail `msg` (std.option-result-and-ordering). -/
theorem unwrap_panics (o : Option T) (msg : String) :
    (∀ p, unwrap o = .error p ↔ o = none ∧ p = ⟨.unwrap, some "called `unwrap` on `None`"⟩) ∧
    (∀ p, expect o msg = .error p ↔ o = none ∧ p = ⟨.unwrap, some msg⟩) ∧
    ∀ x, (unwrap o = .ok x ↔ o = some x) ∧ (expect o msg = .ok x ↔ o = some x) := by
  cases o <;> simp [unwrap, expect, eq_comm]

/-- `filter(keep)` and `is_some_and(p)` call their callback once on the value of a `Some`, and
never on a `None` (std.option-result-and-ordering). -/
theorem filter_logged (o : Option T) (p : T → Bool) (log : List T) :
    (filter o (logged p)).run log = (o.filter p, log ++ o.toList) ∧
      (isSomeAnd o (logged p)).run log = (o.any p, log ++ o.toList) := by
  cases o with
  | none => simp [filter, isSomeAnd]; exact ⟨rfl, rfl⟩
  | some x =>
    constructor
    · cases h : p x <;> simp [filter, logged, h, Option.filter] <;> rfl
    · simp [isSomeAnd, logged]; rfl

/-- `opt.or(other)`. -/
def or (o other : Option T) : Option T :=
  match o with
  | some x => some x
  | none => other

/-- `opt.zip(other)`. -/
def zip (o : Option T) (other : Option U) : Option (T × U) :=
  match o, other with
  | some x, some y => some (x, y)
  | _, _ => none

/-- `opt.to_list()`. -/
def toList (o : Option T) : List T :=
  match o with
  | some x => [x]
  | none => []

/-- `or(other)` holds the value of `self`, or that of `other` when `self` is `None`; `zip(other)`
both values, when both are there; and `to_list()` the value alone
(std.option-result-functions). -/
theorem value_iff (o other : Option T) (p : Option U) :
    (∀ x, or o other = some x ↔ o = some x ∨ o = none ∧ other = some x) ∧
      (∀ x y, zip o p = some (x, y) ↔ o = some x ∧ p = some y) ∧
      ∀ xs, toList o = xs ↔ (∃ x, o = some x ∧ xs = [x]) ∨ o = none ∧ xs = [] := by
  cases o <;> cases p <;> simp [or, zip, toList, eq_comm]

theorem all_loop {b : Option T → Option (Option (List T)) × List T →
      Id (ForInStep (Option (Option (List T)) × List T))}
    (h : ∀ o out, b o (none, out) = match o with
      | some x => pure (.yield (none, push out x))
      | none => pure (.done (some none, out))) (os : List (Option T)) (out : List T) :
    ∃ s, forIn os (none, out) b = pure s ∧
      s.1.getD (some s.2) =
        if os.all Option.isSome then some (out ++ os.filterMap id) else none := by
  induction os generalizing out with
  | nil => exact ⟨(none, out), rfl, by simp⟩
  | cons o os ih =>
    simp only [List.forIn_cons, h]
    cases o with
    | none => exact ⟨(some none, out), rfl, by simp⟩
    | some x =>
      obtain ⟨s, hs, he⟩ := ih (push out x)
      exact ⟨s, by simpa only [pure_bind] using hs, by simpa [push] using he⟩

/-- `Option.all(options)` gives the values when every element is a `Some`, and `None` otherwise
(std.option-result-functions). -/
theorem all_eq (os : List (Option T)) :
    all os = if os.all Option.isSome then some (os.filterMap id) else none := by
  dsimp only [all]
  obtain ⟨s, hs, he⟩ := all_loop (b := fun o s => match o with
    | some x => pure (.yield (none, push s.2 x))
    | _ => pure (.done (some none, s.2))) (by intro o out; cases o <;> rfl) os []
  refine (congrArg Id.run (congrArg (· >>= _) hs)).trans ?_
  rw [List.nil_append] at he
  rw [← he]
  simp only [pure_bind]
  cases s.1 <;> rfl

end Options

namespace Results

/-- `r.unwrap()`. -/
def unwrap (r : Except E T) : Except Panic T :=
  match r with
  | .ok x => .ok x
  | .error _ => .error ⟨.unwrap, some "called `unwrap` on an `Err`"⟩

/-- `r.expect(msg)`. -/
def expect (r : Except E T) (msg : String) : Except Panic T :=
  match r with
  | .ok x => .ok x
  | .error _ => .error ⟨.unwrap, some msg⟩

/-- `r.get()`, which raises. -/
def get (r : Except E T) : ExceptT E m T :=
  match r with
  | .ok x => pure x
  | .error e => throw e

/-- `Result.of(f)`, whose `f` may raise. -/
def of (f : ExceptT E m T) : m (Except E T) :=
  (tryCatch (Except.ok <$> f) fun e => pure (.error e) : ExceptT E m (Except E T)).run >>= fun
    | .ok r => pure r
    | .error e => pure (.error e)

/-- `Result.all(results)`. -/
def all (results : List (Except E T)) : Except E (List T) := Id.run do
  let mut out := []
  for r in results do
    match r with
    | .ok x => out := push out x
    | .error e => return .error e
  return .ok out

/-- `Result.partition(results)`. -/
def partition (results : List (Except E T)) : List T × List E := Id.run do
  let mut oks := []
  let mut errs := []
  for r in results do
    match r with
    | .ok x => oks := push oks x
    | .error e => errs := push errs e
  return (oks, errs)

/-- `res.unwrap_or(d)`: the value of an `Ok`, or `d` (std.option-result-functions). -/
def unwrapOr (r : Except E T) (d : T) : T :=
  match r with
  | .ok x => x
  | .error _ => d

/-- `unwrap()` and `expect(msg)` give the value of an `Ok`, and panic with the kind `unwrap`
exactly on an `Err`, `expect` with the detail `msg` (std.option-result-and-ordering). -/
theorem unwrap_panics (r : Except E T) (msg : String) :
    (∀ p, unwrap r = .error p ↔
      (∃ e, r = .error e) ∧ p = ⟨.unwrap, some "called `unwrap` on an `Err`"⟩) ∧
    (∀ p, expect r msg = .error p ↔ (∃ e, r = .error e) ∧ p = ⟨.unwrap, some msg⟩) ∧
    ∀ x, (unwrap r = .ok x ↔ r = .ok x) ∧ (expect r msg = .ok x ↔ r = .ok x) := by
  cases r <;> simp [unwrap, expect, eq_comm]

/-- `Result.of(f)` calls `f` once, and gives its value as an `Ok` or its raise as an `Err`;
nothing of `f` escapes it but what it does beside raising (std.option-result-and-ordering).

Missing from std.option-result-and-ordering: the order of the variants, which the structural
impls give. -/
theorem of_eq [LawfulMonad m] (f : ExceptT E m T) : of f = f.run := by
  have : (tryCatch (Except.ok <$> f) fun e => pure (.error e) : ExceptT E m (Except E T)).run =
      (fun r => .ok r) <$> f.run := by
    show ExceptT.tryCatch _ _ = _
    simp only [ExceptT.tryCatch, ExceptT.run, ExceptT.mk, Functor.map, ExceptT.map]
    simp only [bind_assoc, map_eq_pure_bind]
    refine bind_congr fun r => ?_
    cases r <;> simp <;> rfl
  rw [of, this]
  simp

/-- `get()` undoes it (std.option-result-and-ordering). -/
theorem of_get [LawfulMonad m] (r : Except E T) : of (get r : ExceptT E m T) = pure r := by
  rw [of_eq]; cases r <;> rfl

/-- The first `Err` of a list. -/
def firstErr : List (Except E T) → Option E
  | [] => none
  | .ok _ :: rs => firstErr rs
  | .error e :: _ => some e

/-- The values of the `Ok`s, in order. -/
def oks (rs : List (Except E T)) : List T :=
  rs.filterMap fun | .ok x => some x | .error _ => none

/-- The errors of the `Err`s, in order. -/
def errs (rs : List (Except E T)) : List E :=
  rs.filterMap fun | .ok _ => none | .error e => some e

theorem firstErr_eq (rs : List (Except E T)) : firstErr rs = (errs rs).head? := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [firstErr, errs] at *; exact ih

theorem all_loop {b : Except E T → Option (Except E (List T)) × List T →
      Id (ForInStep (Option (Except E (List T)) × List T))}
    (h : ∀ r out, b r (none, out) = match r with
      | .ok x => pure (.yield (none, push out x))
      | .error e => pure (.done (some (.error e), out))) (rs : List (Except E T)) (out : List T) :
    ∃ s, forIn rs (none, out) b = pure s ∧
      s.1.getD (.ok s.2) =
        match (errs rs).head? with | none => .ok (out ++ oks rs) | some e => .error e := by
  induction rs generalizing out with
  | nil => exact ⟨(none, out), rfl, by simp [errs, oks]⟩
  | cons r rs ih =>
    simp only [List.forIn_cons, h]
    cases r with
    | error e => exact ⟨(some (.error e), out), rfl, by simp [errs]⟩
    | ok x =>
      obtain ⟨s, hs, he⟩ := ih (push out x)
      refine ⟨s, by simpa only [pure_bind] using hs, ?_⟩
      rw [he]
      simp [errs, oks, push]

/-- `Result.all(results)` gives the values when every element is an `Ok`, and otherwise the
first `Err` (std.option-result-functions). -/
theorem all_eq (rs : List (Except E T)) :
    all rs = match (errs rs).head? with | none => .ok (oks rs) | some e => .error e := by
  dsimp only [all]
  obtain ⟨s, hs, he⟩ := all_loop (b := fun r s => match r with
    | .ok x => pure (.yield (none, push s.2 x))
    | .error e => pure (.done (some (.error e), s.2))) (by intro r out; cases r <;> rfl) rs []
  refine (congrArg Id.run (congrArg (· >>= _) hs)).trans ?_
  rw [List.nil_append] at he
  rw [← he]
  simp only [pure_bind]
  cases s.1 <;> rfl

/-- `Result.partition(results)` gives the values of the `Ok`s and the errors of the `Err`s, in
order (std.option-result-functions). -/
theorem partition_eq (rs : List (Except E T)) : partition rs = (oks rs, errs rs) := by
  dsimp only [partition]
  rw [forIn_fold (fun s r => pure (match r with
    | .ok x => (push s.1 x, s.2)
    | .error e => (s.1, push s.2 e))) (by intro r s; cases r <;> rfl)]
  have h : ∀ (rs : List (Except E T)) (s : List T × List E),
      rs.foldl (fun s r => match r with
        | .ok x => (push s.1 x, s.2)
        | .error e => (s.1, push s.2 e)) s = (s.1 ++ oks rs, s.2 ++ errs rs) := by
    intro rs
    induction rs with
    | nil => intro s; simp [oks, errs]
    | cons r rs ih => intro s; rw [List.foldl_cons, ih]; cases r <;> simp [oks, errs, push]
  simp [h]

end Results

/-! ## `Ordering` -/

/-- `o.reversed()`. -/
def reversed (o : Ordering) : Ordering :=
  match o with | .lt => .gt | .eq => .eq | .gt => .lt

/-- `o.then(other)`. -/
def «then» (o other : Ordering) : Ordering :=
  match o with | .eq => other | _ => o

/-- `reversed()` gives the comparison of the two values the other way round
(std.option-result-functions). -/
theorem reversed_compare [Ord T] [Std.OrientedOrd T] (a b : T) :
    reversed (compare a b) = compare b a := by
  rw [Std.OrientedOrd.eq_swap (a := b) (b := a)]; cases compare a b <;> rfl

/-- `then(other)` orders by a second key: the comparisons of two total preorders, one after the
other, are one, in which two elements are equal when both comparisons are, and otherwise in the
order of the first that isn't (std.option-result-functions). -/
theorem then_order {c d : T → T → Ordering} [Std.TransCmp c] [Std.TransCmp d] :
    Std.TransCmp fun a b => «then» (c a b) (d a b) := by
  have : (fun a b => «then» (c a b) (d a b)) = compareLex c d := by
    funext a b; simp only [«then», compareLex]; cases c a b <;> rfl
  rw [this]; infer_instance

end Stilt.Library
