/-!
# The code a build optimizes

A small imperative language, close to the compiler's MIR, in which the optimizations of a
release build are stated as transformations of code and proved to change nothing that a run
shows (builds.same-meaning).

A variable holds a word: a number of 64 bits, or the address of a list, whose elements are words
in turn, so lists hold lists, and a closure or a record with parts on the heap is a list of what
it holds. Code is statements, branches, loops, blocks that a jump leaves, and calls. A `for`, a
`while`, a `break`, a `continue`, a `return` and a caught `raise` are blocks and jumps, as the
compiler lowers them.

The code has two meanings, given by one run (`Stilt.Builds.Machine`): over values, where each
variable has a value of its own (`Stilt.Builds.ByValue`), and over a heap with counts, where a
copy counts a reference and a write copies first a list that something else holds
(`Stilt.Builds.Counted`).

Every operation is defined on every word, since words carry no types: a list read as a number is 0,
and a number read as a list is an empty one, which no program that the checker accepts does.

What it leaves out: the integer types but `i64`, which every word stands for; strings, whose
storage no write reaches; maps; threads, and with them the mark that threads share an object;
and an uncounted local that borrows a list, which here is the variable it was read from.
-/

namespace Stilt

namespace Builds

/-- A variable of a function. -/
abbrev Var := Nat

/-- The name of a block, which a jump leaves. -/
abbrev Label := Nat

/-- A place in the source, which a panic reports (program.panic-report). -/
abbrev Loc := Nat

/-- What kind of panic a check gives (effects.panic-kinds). -/
inductive Kind where
  | overflow
  | divide
  | index
  | user
deriving DecidableEq, Repr

/-- Why a statement gives no state: a panic, or a **fault**, which no build may meet: an operation
that goes without its check where the check would have failed, or a list's count tested where there
is no list. What a machine does then isn't defined. -/
inductive Stop where
  | panic (loc : Loc) (kind : Kind)
  | fault
deriving DecidableEq, Repr

/-- How an operation goes: with its check, which panics at a place, or without it, by a proof that
the check can't fail there (builds.dropped-checks). -/
inductive Check where
  | checked (loc : Loc)
  | proved
deriving DecidableEq, Repr

/-- What an operation whose operands its check rejects does. -/
def Check.stop (kind : Kind) : Check → Stop
  | .checked loc => .panic loc kind
  | .proved => .fault

/-- An operation on numbers, which gives a number, or none for the operands that its check rejects:
a sum out of range, a divisor of 0. `total` says that it rejects none, as `+%` and `<` don't. -/
structure Prim where
  eval : List Int64 → Except Kind Int64
  total : Bool
  sound : total = true → ∀ ns, ∃ n, eval ns = .ok n

/-- A number to read: a literal or a variable's. -/
inductive Atom where
  | num (n : Int64)
  | var (x : Var)
deriving DecidableEq, Repr

/-- A value to hand on: a number, a copy of a variable's, which counts a reference, or the
variable's own, which leaves 0 there. -/
inductive Opd where
  | num (n : Int64)
  | copy (x : Var)
  | take (x : Var)
deriving DecidableEq, Repr

/-- A statement. A `path` is the indexes that lead from a variable's list to a list or an element
inside it. A write tests, at each list on its path, whether something else holds it, and copies
it first when something does; `skip` counts the tests left out, from the outermost list. -/
inductive Stmt where
  /-- `d = a`. -/
  | set (d : Var) (a : Opd)
  /-- `d = p(args)`. -/
  | prim (d : Var) (p : Prim) (args : List Atom) (chk : Check)
  /-- `d = []`, a new list. -/
  | new (d : Var)
  /-- `d = x[path].len()`. -/
  | len (d x : Var) (path : List Atom) (chk : Check)
  /-- `d = x.len()`, where a loop over the elements of `x` starts. A length is an `i64`, so a list
  that a machine can hold has fewer than 2^63 elements, and one with more is a fault. -/
  | extent (d x : Var)
  /-- `d = x[path]`, a number, which counts nothing. -/
  | read (d x : Var) (path : List Atom) (chk : Check)
  /-- `d = x[path]`, a copy of any element. -/
  | get (d x : Var) (path : List Atom) (chk : Check)
  /-- `d = x[path]`, copied into the buffer that `d` holds, which nothing else may hold. -/
  | refill (d x : Var) (path : List Atom) (chk : Check)
  /-- `x[path] = a`. -/
  | store (x : Var) (path : List Atom) (a : Opd) (chk : Check) (skip : Nat)
  /-- `x[path].push(a)`. -/
  | push (x : Var) (path : List Atom) (a : Opd) (chk : Check) (skip : Nat)
  /-- Makes the list at `x[path]` and each list on the way unique, which shows nothing. -/
  | unique (x : Var) (path : List Atom)
  /-- `d` takes the next number of the input. -/
  | input (d : Var)
  /-- Writes a number to the output. -/
  | print (a : Atom)
  /-- Panics. -/
  | panic (loc : Loc)

/-- Code. -/
inductive Code where
  | skip
  | stmt (s : Stmt)
  /-- Runs `a`, then `b` when `a` reached its end. -/
  | seq (a b : Code)
  /-- Runs `a` when the number isn't 0, and `b` when it is. -/
  | ite (c : Atom) (a b : Code)
  /-- Runs `c`, which a jump to `k` leaves. -/
  | block (k : Label) (c : Code)
  /-- Runs `c` again each time it reaches its end. -/
  | loop (c : Code)
  /-- Leaves the block `k` around it. -/
  | br (k : Label)
  /-- Calls a function, which takes the places `refs` `inout` and the values `args`. -/
  | call (f : Nat) (refs : List Var) (args : List Opd)

@[inherit_doc] scoped infixr:60 " ;; " => Code.seq

/-- A function: which of its parameters its signature says are lists, and its body. Its first
parameters are those that it takes `inout`, and a call that gives it no list for one of `lists`
is a fault. -/
structure Fn where
  lists : List Var
  body : Code

/-- A program: its functions, which calls name by position. -/
abbrev Prog := List Fn

/-- What a run shows and reads: the numbers printed, and those of the input not read yet. -/
structure World where
  out : List Int64 := []
  input : List Int64 := []
deriving DecidableEq, Repr

/-! ## Frames

A frame is a list of what its variables hold, in which a variable never set holds 0. -/

variable {α β : Type}

/-- What a frame holds at `x`. -/
def look [Inhabited α] : List α → Var → α
  | [], _ => default
  | a :: _, 0 => a
  | _ :: as, x + 1 => look as x

/-- A frame with `a` at `x`. -/
def put [Inhabited α] : List α → Var → α → List α
  | [], 0, a => [a]
  | [], x + 1, a => default :: put [] x a
  | _ :: bs, 0, a => a :: bs
  | b :: bs, x + 1, a => b :: put bs x a

@[simp] theorem look_nil [Inhabited α] (x : Var) : look ([] : List α) x = default := rfl

theorem look_put [Inhabited α] (as : List α) (x y : Var) (a : α) :
    look (put as x a) y = if y = x then a else look as y := by
  induction x generalizing as y with
  | zero => cases as <;> cases y <;> simp [put, look]
  | succ x ih => cases as <;> cases y <;> simp [put, look, ih]

@[simp] theorem look_put_same [Inhabited α] (as : List α) (x : Var) (a : α) :
    look (put as x a) x = a := by simp [look_put]

theorem look_put_ne [Inhabited α] (as : List α) {x y : Var} (a : α) (h : y ≠ x) :
    look (put as x a) y = look as y := by simp [look_put, h]

theorem map_put [Inhabited α] [Inhabited β] (g : α → β) (hg : g default = default)
    (as : List α) (x : Var) (a : α) : (put as x a).map g = put (as.map g) x (g a) := by
  induction x generalizing as with
  | zero => cases as <;> simp [put]
  | succ x ih => cases as <;> simp [put, ih, hg]

theorem look_map [Inhabited α] [Inhabited β] (g : α → β) (hg : g default = default)
    (as : List α) (x : Var) : look (as.map g) x = g (look as x) := by
  induction as generalizing x with
  | nil => simp [hg]
  | cons b bs ih => cases x <;> simp [look, ih]

theorem put_look [Inhabited α] (as : List α) (x : Var) (h : x < as.length) :
    put as x (look as x) = as := by
  induction x generalizing as with
  | zero => cases as with
    | nil => simp at h
    | cons a as => rfl
  | succ x ih => cases as with
    | nil => simp at h
    | cons a as => simp only [put, look]; rw [ih as (by simpa using h)]

theorem look_out [Inhabited α] (as : List α) (x : Var) (h : as.length ≤ x) :
    look as x = default := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => cases x with
    | zero => simp at h
    | succ x => exact ih x (by simpa using h)

/-- What a frame holds at its first `k` variables. -/
def firsts [Inhabited α] (as : List α) (k : Nat) : List α := (List.range k).map (look as)

theorem firsts_eq [Inhabited α] (as : List α) (k : Nat) :
    firsts as k = as.take k ++ List.replicate (k - as.length) default := by
  induction k generalizing as with
  | zero => simp [firsts]
  | succ k ih =>
    have h : firsts as (k + 1) = look as 0 :: firsts as.tail k := by
      simp only [firsts, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      cases as <;> rfl
    rw [h, ih]
    cases as with
    | nil => simp [List.replicate_succ]
    | cons a as => simp [look]

theorem firsts_length [Inhabited α] (as : List α) (k : Nat) : (firsts as k).length = k := by
  simp [firsts]

/-- The position in a list of `n` elements that an index names, if it is in bounds. -/
def slot? (i : Int64) (n : Nat) : Option Nat :=
  if 0 ≤ i.toInt ∧ i.toInt < n then some i.toInt.toNat else none

theorem slot?_lt {i : Int64} {n k : Nat} (h : slot? i n = some k) : k < n := by
  unfold slot? at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · simp at h

/-- The variables that a path reads. -/
def pathVars (path : List Atom) : List Var :=
  path.filterMap fun | .num _ => none | .var x => some x

end Builds

end Stilt
