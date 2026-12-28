import Stilt.Builds.Machine

/-!
# Code over values

What code means: each variable holds a value of its own, a write changes one variable's value and
no other's (values.independent-copies), and nothing is counted. Making a list unique shows nothing
here, and is a fault when there is no list to make unique.
-/

namespace Stilt

namespace Builds

/-- A value: a number, or a list of values. -/
inductive Val where
  | num (n : Int64)
  | list (vs : List Val)

instance : Inhabited Val := ⟨.num 0⟩

/-- The number that a value is, 0 for a list. -/
def Val.toNum : Val → Int64
  | .num n => n
  | .list _ => 0

/-- The elements of a value, none for a number. -/
def Val.items : Val → List Val
  | .num _ => []
  | .list vs => vs

/-- Whether a value is a list. -/
def Val.isList : Val → Bool
  | .num _ => false
  | .list _ => true

/-- The part of a value at a path. -/
def Val.look (chk : Check) : List Int64 → Val → Except Stop Val
  | [], v => .ok v
  | i :: is, v =>
    match slot? i v.items.length with
    | some k => Val.look chk is (v.items.getD k default)
    | none => .error (chk.stop .index)

/-- A value with `leaf` applied to its part at a path. -/
def Val.modify (chk : Check) (leaf : Val → Except Stop Val) : List Int64 → Val → Except Stop Val
  | [], v => leaf v
  | i :: is, v =>
    match slot? i v.items.length with
    | some k =>
      match Val.modify chk leaf is (v.items.getD k default) with
      | .ok w => .ok (.list (v.items.set k w))
      | .error e => .error e
    | none => .error (chk.stop .index)

/-- A list with a value added at its end. -/
def Val.push (new : Val) (v : Val) : Except Stop Val := .ok (.list (v.items ++ [new]))

/-- A list as it is, and a fault when it is no list. -/
def Val.same : Val → Except Stop Val
  | .list vs => .ok (.list vs)
  | .num _ => .error .fault

/-- The state of a run over values. -/
structure VState where
  vars : List Val
  world : World

/-- The number that an atom reads, `num` being what a variable gives. -/
def Atom.eval (num : Var → Int64) : Atom → Int64
  | .num n => n
  | .var x => num x

namespace ByValue

/-- The number a variable holds. -/
def num (s : VState) (x : Var) : Int64 := (look s.vars x).toNum

/-- The numbers that atoms read. -/
def nums (s : VState) (as : List Atom) : List Int64 := as.map (Atom.eval (num s))

/-- `s` with `v` at `x`. -/
def set (s : VState) (x : Var) (v : Val) : VState := { s with vars := put s.vars x v }

/-- The value of an operand, and the state it leaves. -/
def operand (s : VState) : Opd → Val × VState
  | .num n => (.num n, s)
  | .copy x => (look s.vars x, s)
  | .take x => (look s.vars x, set s x default)

/-- The variable `x` with its part at a path changed by `leaf`. -/
def change (s : VState) (x : Var) (is : List Int64) (chk : Check)
    (leaf : Val → Except Stop Val) : Except Stop VState :=
  match Val.modify chk leaf is (look s.vars x) with
  | .ok v => .ok (set s x v)
  | .error e => .error e

/-- What a statement does. -/
def step : Stmt → VState → Except Stop VState
  | .set d a, s => .ok (set (operand s a).2 d (operand s a).1)
  | .prim d p args chk, s =>
    match p.eval (nums s args) with
    | .ok n => .ok (set s d (.num n))
    | .error k => .error (chk.stop k)
  | .new d, s => .ok (set s d (.list []))
  | .len d x path chk, s =>
    match Val.look chk (nums s path) (look s.vars x) with
    | .ok v => .ok (set s d (.num (.ofNat v.items.length)))
    | .error e => .error e
  | .extent d x, s =>
    if (look s.vars x).items.length < 2 ^ 63 then
      .ok (set s d (.num (.ofNat (look s.vars x).items.length)))
    else .error .fault
  | .read d x path chk, s =>
    match Val.look chk (nums s path) (look s.vars x) with
    | .ok v => .ok (set s d (.num v.toNum))
    | .error e => .error e
  | .get d x path chk, s | .refill d x path chk, s =>
    match Val.look chk (nums s path) (look s.vars x) with
    | .ok v => .ok (set s d v)
    | .error e => .error e
  | .store x path a chk _, s =>
    change (operand s a).2 x (nums s path) chk fun _ => .ok (operand s a).1
  | .push x path a chk _, s =>
    change (operand s a).2 x (nums s path) chk (Val.push (operand s a).1)
  | .unique x path, s => change s x (nums s path) .proved Val.same
  | .input d, s =>
    .ok { vars := put s.vars d (.num (s.world.input.headD 0)),
          world := { s.world with input := s.world.input.tail } }
  | .print a, s =>
    .ok { s with world := { s.world with out := s.world.out ++ [a.eval (num s)] } }
  | .panic loc, _ => .error (.panic loc .user)

/-- Whether a branch is taken: its number isn't 0. -/
def test (a : Atom) (s : VState) : Bool := a.eval (num s) != 0

/-- The values of operands, from left to right, and the state they leave. -/
def operands (s : VState) : List Opd → List Val × VState
  | [] => ([], s)
  | a :: as =>
    let r := operands (operand s a).2 as
    ((operand s a).1 :: r.1, r.2)

/-- The variables `xs` given the values `vs`, from left to right. -/
def putAll (s : VState) : List Var → List Val → VState
  | x :: xs, v :: vs => putAll (set s x v) xs vs
  | _, _ => s

/-- Whether the variables `xs` hold lists. -/
def areLists (vars : List Val) (xs : List Var) : Bool := xs.all fun x => (look vars x).isList

/-- The start of a call: the arguments' values, then the `inout` ones, which the callee holds while
it runs. A signature that the arguments don't meet is a fault. -/
def enter (f : Fn) (refs : List Var) (args : List Opd) (s : VState) :
    Except Stop (VState × VState) :=
  let r := operands s args
  let q := operands r.2 (refs.map .take)
  if areLists (q.1 ++ r.1) f.lists then .ok (q.2, ⟨q.1 ++ r.1, s.world⟩) else .error .fault

/-- The end of a call: each `inout` argument holds what the callee left in its parameter
(values.inout-arguments). -/
def leave (_ : Fn) (refs : List Var) (caller callee : VState) : Except Stop VState :=
  .ok (putAll { caller with world := callee.world } refs (firsts callee.vars refs.length))

/-- Code over values. -/
def machine : Machine VState where
  step := step
  test := test
  enter := enter
  leave := leave

end ByValue

end Builds

end Stilt
