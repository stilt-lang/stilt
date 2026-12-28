import Stilt.Numbers

/-!
# Functions of the standard library, on values

The modules under `Stilt.Library` hold the functions that `std/` writes in Stilt, each as a
Lean function whose body is the body in `std/`, statement by statement, and prove what
chapter 17 of the Reference says of it. They stand beside the calculus and use only its
integer types and its kinds of panics.

* A `List<T>` is a Lean list, and a `str` a Lean string or its UTF-8 bytes, as the module
  that uses it says.
* A callback is a function into any lawful monad `m`, which stands for whatever the callback
  does: a raise, a write, a change of a variable that it captures. A statement about every
  `m` is a statement about every callback.
* A function that panics gives an `Except Panic`.
* The arithmetic of the source is checked wherever a value that the caller gives takes part
  in it (`IntTy.checked`). An index or a count that a function computes from a list alone lies
  from -1 to the list's length, which is an `i64` (`Lists.index_fits`), so it is an integer
  here, and adding to it never overflows.
* `==` on a type parameter is its `BEq`, and `compare` its `Ord`. Neither has effects here.
-/

namespace Stilt.Library

/-- How a function panics: its kind, and its detail where the function's paragraph gives one
(std.no-panics-by-default). -/
structure Panic where
  kind : PanicKind
  detail : Option String := none
  deriving DecidableEq, Repr

/-- A panic that a function of the library writes as `panic(message)`. -/
def Panic.explicit (message : String) : Panic := ⟨.explicit, some message⟩

/-- What a function that calls callbacks in `m` and may panic gives. -/
abbrev Call (m : Type → Type) := ExceptT Panic m

deriving instance DecidableEq for Except

/-- `n`, the exact result of an operator on the type `k`, or its panic with `overflow`. -/
def _root_.Stilt.IntTy.checked (k : IntTy) (n : Int) : Except Panic Int :=
  if k.Contains n then .ok n else .error ⟨.overflow, none⟩

/-- An operator checked here panics exactly when the calculus's does. -/
theorem _root_.Stilt.IntTy.checked_check (k : IntTy) (n : Int) :
    k.check n = (k.checked n).mapError fun p => .panic p.kind := by
  unfold IntTy.check IntTy.checked
  split <;> rfl

theorem _root_.Stilt.IntTy.checked_ok {k : IntTy} {n : Int} (h : k.Contains n) :
    k.checked n = .ok n := by simp [IntTy.checked, h]

theorem _root_.Stilt.IntTy.checked_error {k : IntTy} {n : Int} (h : ¬ k.Contains n) :
    k.checked n = .error ⟨.overflow, none⟩ := by simp [IntTy.checked, h]

theorem i64_contains {n : Int} :
    IntTy.i64.Contains n ↔ -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := by
  simp [IntTy.Contains, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]

theorem u64_contains {n : Int} :
    IntTy.u64.Contains n ↔ 0 ≤ n ∧ n ≤ 18446744073709551615 := by
  simp [IntTy.Contains, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]

/-- Division truncates toward zero, and halves a natural number downward. -/
theorem half_natCast (n : Nat) : (n : Int).tdiv 2 = ((n / 2 : Nat) : Int) := rfl

theorem half_nonneg {n : Int} (h : 0 ≤ n) : n.tdiv 2 = n / 2 := Int.tdiv_eq_ediv_of_nonneg h

namespace Lists

variable {T : Type}

/-- `xs.len()`. -/
def len (xs : List T) : Int := xs.length

/-- A length that is an `i64`, as that of every list of a program is: none holds more than 2^48
elements. -/
def Fits (xs : List T) : Prop := IntTy.i64.Contains (len xs)

/-- What a function computes from a list's length without leaving -1 to the length, and one
more than an index of the list, is an `i64`. -/
theorem index_fits {xs : List T} (h : Fits xs) {i : Int} (lo : -1 ≤ i) (hi : i ≤ len xs) :
    IntTy.i64.Contains i := by
  simp only [Fits, i64_contains] at *
  omega

/-- `xs.push(x)`, as the list it leaves. -/
def push (xs : List T) (x : T) : List T := xs ++ [x]

/-- `xs.get(i)`, native. -/
def get (xs : List T) (i : Int) : Option T := if 0 ≤ i then xs[i.toNat]? else none

/-- `xs[i]`, native. -/
def index (xs : List T) (i : Int) : Except Panic T :=
  match get xs i with
  | some x => .ok x
  | none => .error ⟨.bounds, none⟩

/-- `xs[i] = x`, native, as the list it leaves. -/
def store (xs : List T) (i : Int) (x : T) : Except Panic (List T) :=
  if 0 ≤ i ∧ i < len xs then .ok (xs.set i.toNat x) else .error ⟨.bounds, none⟩

/-- `xs.pop()`, native: the last element, and the list it leaves. -/
def pop (xs : List T) : Option (T × List T) := xs.getLast?.map fun x => (x, xs.dropLast)

theorem get_natCast (xs : List T) (i : Nat) : get xs i = xs[i]? := by simp [get]

/-- `get(i)` is `None` unless `0 ≤ i < len` (std.lists). -/
theorem get_eq_none {xs : List T} {i : Int} : get xs i = none ↔ ¬ (0 ≤ i ∧ i < len xs) := by
  unfold get len
  split
  · rw [List.getElem?_eq_none_iff]; omega
  · simp; omega

theorem get_eq_some {xs : List T} {i : Int} (h : 0 ≤ i ∧ i < len xs) :
    get xs i = some (xs[i.toNat]'(by unfold len at h; omega)) := by
  unfold len at h
  simp [get, h.1, List.getElem?_eq_getElem (show i.toNat < xs.length by omega)]

/-- Indexing panics with `bounds` exactly when `0 ≤ i < len` doesn't hold (std.lists). -/
theorem index_panics {xs : List T} {i : Int} {p : Panic} :
    index xs i = .error p ↔ ¬ (0 ≤ i ∧ i < len xs) ∧ p = ⟨.bounds, none⟩ := by
  unfold index
  by_cases h : 0 ≤ i ∧ i < len xs
  · simp [get_eq_some h, h]
  · simp [get_eq_none.2 h, h, eq_comm]

/-- Storing panics with `bounds` exactly when `0 ≤ i < len` doesn't hold (std.lists). -/
theorem store_panics {xs : List T} {i : Int} {x : T} {p : Panic} :
    store xs i x = .error p ↔ ¬ (0 ≤ i ∧ i < len xs) ∧ p = ⟨.bounds, none⟩ := by
  unfold store
  split <;> simp_all [eq_comm]

theorem pop_nil : pop ([] : List T) = none := rfl

theorem pop_push (xs : List T) (x : T) : pop (push xs x) = some (x, xs) := by simp [pop, push]

theorem pop_eq_some {xs ys : List T} {x : T} : pop xs = some (x, ys) ↔ xs = push ys x := by
  constructor
  · intro h
    rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
    · simp [pop] at h
    · rw [List.concat_eq_append] at h ⊢
      have := pop_push zs z
      unfold push at this
      rw [this] at h
      cases h; rfl
  · rintro rfl; exact pop_push ys x

theorem pop_eq_none {xs : List T} : pop xs = none ↔ xs = [] := by simp [pop]

end Lists

end Stilt.Library
