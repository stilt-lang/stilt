import Stilt.Staging.FillFree

/-!
# The code that a macro runs

A small calculus of the bodies of procedural macros (macros.procedural-bodies): numbers,
Booleans, strings, lists, names and code, `let`, `if`, calls of functions by name with recursion,
natives, a loop that carries a value, `raise` of a `meta.Error`, and quotes, which write code of the
main calculus and splice code, names and literals into it. A name is one of a part's or one that
`fresh` makes (`freshName`): no other form gives one (macros.tokens-and-code). The language has no form that reads or writes the
world, a file or a variable of another use, which is what a body whose row holds no `io` comes to.

`run` counts steps as macros.step-limits does: one for the body, one for each call, one for each
native's call and one for each turn of a loop. It stops a run that takes more than its steps or
calls deeper than its frames, and one that panics. `fuel` bounds the evaluator only; no result
depends on it (`Stilt.Staging.MetaEnds`).
-/

namespace Stilt.Staging.Meta

/-- The natives that the calculus has: adding integers, joining strings, comparing integers,
the length of a list, an element of a list, which panics out of its bounds, and the text of a name
(macros.tokens-and-code). -/
inductive Native | add | join | less | len | get | text
  deriving DecidableEq

/-- The code of a macro. A quote is the code it writes in the expansion `k`, whose names it marks
with `k`, and a splice for each of its holes. The code is given the names among what is spliced, in
order, so that it may bind one; as a variable, a name fills its hole. -/
inductive Term where
  | var (x : Name)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (es : List Term)
  | letE (x : Name) (e body : Term)
  | ite (c a b : Term)
  | native (p : Native) (es : List Term)
  | call (f : Name) (es : List Term)
  /-- `var a = init; for x in xs { a = body }; a`. -/
  | loop (a x : Name) (init xs body : Term)
  | quote (holes : List Name) (code : Nat → List Name → Expr) (splices : List Term)
  /-- `meta.fresh(e)`. -/
  | fresh (e : Term)
  | raise (e : Term)

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (vs : List Val)
  | name (x : Name)
  | code (e : Expr)

/-- A function of the macro's module. -/
structure Fn where
  name : Name
  params : List Name
  body : Term

/-- Why a run stops (macros.step-limits). -/
inductive Stop | steps | frames | panic
  deriving DecidableEq

/-- How a run ends: with a value, raising, stopped, or stuck, which no typed macro is. -/
inductive End (α : Type) where
  | val (a : α)
  | raised (e : Val)
  | stopped (s : Stop)
  | stuck

/-- A run, from the steps that it may still take to how it ends and what is left of them, or
nothing when the evaluator has no fuel left. -/
def Run (α : Type) : Type := Nat → Option (End α × Nat)

namespace Run

def pure {α : Type} (a : α) : Run α := fun n => some (.val a, n)

def bind {α β : Type} (m : Run α) (f : α → Run β) : Run β := fun n =>
  match m n with
  | none => none
  | some (.val a, n') => f a n'
  | some (.raised e, n') => some (.raised e, n')
  | some (.stopped s, n') => some (.stopped s, n')
  | some (.stuck, n') => some (.stuck, n')

instance : Monad Run where
  pure := pure
  bind := bind

def ends {α : Type} (e : End α) : Run α := fun n => some (e, n)

/-- Takes one step, or stops. -/
def step {α : Type} (m : Run α) : Run α
  | 0 => some (.stopped .steps, 0)
  | n + 1 => m n

end Run

abbrev Env := List (Name × Val)

/-- What a spliced value stands for in the code: a value of code as itself, a name as a variable, and
a number, a Boolean and a string as a literal of its value (macros.literal-splices). -/
def Val.spliced? : Val → Option Expr
  | .code e => some e
  | .name x => some (.var x)
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .str s => some (.op (.str s) [])
  | .list _ => none

/-- The names among values. -/
def names (vs : List Val) : List Name := vs.filterMap fun
  | .name x => some x
  | _ => none

/-- The name that `fresh(s)` makes in the expansion `k`, with `n` steps left: no name of a program
begins with a `#`, and each call leaves fewer steps than those before it. -/
def freshName (k n : Nat) (s : String) : Name :=
  String.ofList (List.replicate (k + 1) '#' ++ (List.replicate (n + 1) '~' ++ '.' :: s.toList))

/-- The text of a name: that of the user's as it is written, and what `fresh` was given. -/
def textOf (x : Name) : String :=
  match x.toList with
  | '#' :: cs => String.ofList (((cs.dropWhile (· == '#')).dropWhile (· == '~')).drop 1)
  | cs => String.ofList cs

def Native.run : Native → List Val → Run Val
  | .add, [.int m, .int n] => pure (.int (m + n))
  | .join, [.str s, .str t] => pure (.str (s ++ t))
  | .less, [.int m, .int n] => pure (.bool (decide (m < n)))
  | .len, [.list vs] => pure (.int vs.length)
  | .get, [.list vs, .int i] => match vs[i.toNat]? with
    | some v => if i < 0 then .ends (.stopped .panic) else pure v
    | none => .ends (.stopped .panic)
  | .text, [.name x] => pure (.str (textOf x))
  | _, _ => .ends .stuck

/-- A call of `fresh`, which takes a step. -/
def makeFresh (k : Nat) : Val → Run Val
  | .str s => .step fun n => some (.val (.name (freshName k n s)), n)
  | _ => .ends .stuck

/-- The values of a list of terms, left to right. -/
def evalAll (ev : Term → Run Val) : List Term → Run (List Val)
  | [] => pure []
  | t :: ts => do
    let v ← ev t
    let vs ← evalAll ev ts
    pure (v :: vs)

/-- The turns of a loop, each one step. -/
def turns (body : Val → Val → Run Val) : Val → List Val → Run Val
  | a, [] => pure a
  | a, v :: vs => .step do
    let a' ← body a v
    turns body a' vs

/-- The evaluator. `k` is the expansion, `frames` how many more calls may be nested. -/
def eval (fns : List Fn) (k : Nat) : (fuel frames : Nat) → Env → Term → Run Val
  | 0, _, _, _ => fun _ => none
  | fuel + 1, frames, env, t => match t with
    | .var x => match env.lookup x with
      | some v => pure v
      | none => .ends .stuck
    | .int n => pure (.int n)
    | .bool b => pure (.bool b)
    | .str s => pure (.str s)
    | .list es => do
      let vs ← evalAll (eval fns k fuel frames env) es
      pure (.list vs)
    | .letE x e body => do
      let v ← eval fns k fuel frames env e
      eval fns k fuel frames ((x, v) :: env) body
    | .ite c a b => do
      match ← eval fns k fuel frames env c with
      | .bool true => eval fns k fuel frames env a
      | .bool false => eval fns k fuel frames env b
      | _ => .ends .stuck
    | .native p es => do
      let vs ← evalAll (eval fns k fuel frames env) es
      .step (p.run vs)
    | .call f es => do
      let vs ← evalAll (eval fns k fuel frames env) es
      match fns.find? (·.name == f) with
      | some d =>
        if d.params.length = vs.length then
          .step (match frames with
            | 0 => .ends (.stopped .frames)
            | frames + 1 => eval fns k fuel frames (d.params.zip vs) d.body)
        else .ends .stuck
      | none => .ends .stuck
    | .loop a x init xs body => do
      let v ← eval fns k fuel frames env init
      match ← eval fns k fuel frames env xs with
      | .list vs => turns (fun a' v => eval fns k fuel frames ((x, v) :: (a, a') :: env) body) v vs
      | _ => .ends .stuck
    | .quote hs code es => do
      let vs ← evalAll (eval fns k fuel frames env) es
      match vs.mapM Val.spliced? with
      | some cs => if hs.length = cs.length then pure (.code (fill (hs.zip cs) (code k (names vs)))) else .ends .stuck
      | none => .ends .stuck
    | .fresh e => do
      let v ← eval fns k fuel frames env e
      makeFresh k v
    | .raise e => do
      let v ← eval fns k fuel frames env e
      .ends (.raised v)

/-- The limits of a macro's run (macros.step-limits). -/
def maxSteps : Nat := 10000000
def maxFrames : Nat := 10000

/-- The run of a macro on its parts: its body is the first step and the first frame. Its module's
functions, and the macro's own, are `fns`. -/
def runMacro (fns : List Fn) (k fuel : Nat) (m : Fn) (parts : List Val)
    (steps : Nat := maxSteps) (frames : Nat := maxFrames) : Option (End Val × Nat) :=
  Run.step (match frames with
    | 0 => .ends (.stopped .frames)
    | frames + 1 => eval fns k fuel frames (m.params.zip parts) m.body) steps

end Stilt.Staging.Meta
