import Stilt.Counts.Tree

/-!
# A machine with two memories

Programs of registers, jumps and calls, close to what a build runs, over any memory that has the
operations of `Ops`. Over **values** (`byValue`), each register has a value of its own, a store
gives what each handle holds, and nothing is counted or freed: that is what a program means. Over
the **counted heap** (`counted`), a copy counts a reference, a register that is set releases what
it held, and a write copies first what something else holds.

A run takes a schedule, which says before which steps a collection of cycles runs. The runtime
decides that from how many candidates there are and how much the heap has grown, so a theorem
about every schedule covers it.

A closure is a node of what it captures. A `when` is two exchanges, one at each end of its block,
and the registers hold the shared value in between (shared.when). A task is a call, as in the
sequential run (tasks.sequential-run). A panic ends the run, with its kind.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put slot?)

/-- An instruction. -/
inductive Instr where
  /-- `d = n`. -/
  | num (d : Var) (n : Int64)
  /-- `d = f(xs)`, on numbers, or a panic. -/
  | op (d : Var) (f : List Int64 → Except PanicKind Int64) (xs : List Var)
  /-- `d = f(xs)`, on values without handles, read whole, or a panic: an operation of strings, or
  one that compares or shows values. Each object of what it gives is new. -/
  | compute (d : Var) (f : List Tree → Except PanicKind Tree) (xs : List Var)
  /-- `d = x`, a copy. -/
  | copy (d x : Var)
  /-- `d = x`, the last use of `x`. -/
  | move (d x : Var)
  /-- `d` is a new list, record, variant or closure of copies of `xs`. -/
  | node (d : Var) (xs : List Var)
  /-- `d` is one too, in the memory of what `x` was when nothing else holds it. -/
  | rebuild (d x : Var) (xs : List Var)
  /-- `d = x[i]`, a copy of a part. -/
  | part (d x i : Var)
  /-- `d = x.len()`. -/
  | len (d x : Var)
  /-- `x[i] = y`. -/
  | set (x i y : Var)
  /-- `x.push(y)`. -/
  | push (x y : Var)
  /-- A copy of what `x` holds goes in `x` when something else holds it too: what a caller does for
  an in-place parameter (facts.copy-at-call). -/
  | own (x : Var)
  /-- `d = Shared.new(x)`. -/
  | share (d x : Var)
  /-- What the handle `x` holds and what `y` holds change places. -/
  | swap (x y : Var)
  /-- Shows a value without handles. -/
  | print (x : Var)
  | input (d : Var)
  | jump (l : Nat)
  /-- Goes to `l` when `x` isn't 0. -/
  | branch (x : Var) (l : Nat)
  /-- Calls the function `f` with what `xs` hold, and puts what it returns in `ys`. -/
  | call (f : Nat) (xs ys : List Var)
  /-- Returns what `xs` hold. -/
  | ret (xs : List Var)

/-- A program: the instructions of each function. -/
abbrev Prog := List (List Instr)

/-- What a memory `M` whose words are `α` does. -/
structure Ops (M α : Type) where
  num : Int64 → α
  toNum : α → Except Stop Int64
  /-- The value that a word stands for, when it holds no handle. -/
  whole : M → α → Except Stop Tree
  copy : M → α → Except Stop (M × α)
  drop : M → List α → Except Stop M
  node : M → List α → M × α
  rebuild : M → α → List α → Except Stop (M × α)
  part : M → α → Int64 → Except Stop (M × α)
  len : M → α → Except Stop Int64
  set : M → α → Int64 → α → Except Stop (M × α)
  push : M → α → α → Except Stop (M × α)
  own : M → α → Except Stop (M × α)
  share : M → α → M × α
  swap : M → α → α → Except Stop (M × α)
  /-- What runs at the points of the schedule. -/
  collect : M → M

/-- What an operation gives, or its panic. -/
def panics {β : Type} : Except PanicKind β → Except Stop β
  | .ok n => .ok n
  | .error k => .error (.panic k)

/-- A length as an `i64`, which panics when it doesn't fit. -/
def lenOf (n : Nat) : Except Stop Int64 :=
  if n < 2 ^ 63 then .ok (.ofNat n) else .error (.panic .overflow)

/-! ## Over values -/

/-- What a node holds. -/
def Val.items : Val → Except Stop (List Val)
  | .node vs => .ok vs
  | _ => .error .stuck

/-- The number that a value is. -/
def Val.toNum : Val → Except Stop Int64
  | .num n => .ok n
  | _ => .error .stuck

/-- What programs mean. The store holds each handle's value, and keeps it for good. -/
def byValue : Ops (List Val) Val where
  num := .num
  toNum := Val.toNum
  whole _ v := v.whole
  copy σ v := .ok (σ, v)
  drop σ _ := .ok σ
  node σ vs := (σ, .node vs)
  rebuild σ _ vs := .ok (σ, .node vs)
  part σ x i := do
    let vs ← x.items
    match slot? i vs.length with
    | some k => pure (σ, vs.getD k default)
    | none => .error (.panic .bounds)
  len _ x := do lenOf (← x.items).length
  set σ x i v := do
    let vs ← x.items
    match slot? i vs.length with
    | some k => pure (σ, .node (vs.set k v))
    | none => .error (.panic .bounds)
  push σ x v := do return (σ, .node ((← x.items) ++ [v]))
  own σ x := do return (σ, .node (← x.items))
  share σ v := (σ ++ [v], .handle σ.length)
  swap σ x v :=
    match x with
    | .handle k => .ok (σ.set k v, σ.getD k default)
    | _ => .error .stuck
  collect σ := σ

/-! ## Over the counted heap -/

/-- The value that a word stands for, whose objects are at most `n` deep in one another. -/
def Mem.whole (m : Mem) : Nat → Word → Except Stop Tree
  | _, .num n => .ok (.num n)
  | 0, .ref _ => .error .fault
  | n + 1, .ref a => do return .node (← each (m.whole n) (← m.items (.ref a)))

/-- What a build runs. -/
def counted : Ops Mem Word where
  num := .num
  toNum | .num n => .ok n | .ref _ => .error .stuck
  whole m w := m.whole (m.heap.length + 1) w
  copy m w := do return (← m.dup w, w)
  drop := Mem.drop
  node := Mem.node
  rebuild := Mem.rebuild
  part m x i := do
    let ws ← m.items x
    match slot? i ws.length with
    | some k => return (← m.dup (ws.getD k default), ws.getD k default)
    | none => .error (.panic .bounds)
  len m x := do lenOf (← m.items x).length
  set m x i w := do
    let ws ← m.items x
    match slot? i ws.length with
    | some k =>
      let (m, x) ← m.own x
      return (← m.edit x fun ws => (ws.set k w, [ws.getD k default]), x)
    | none => .error (.panic .bounds)
  push m x w := do
    let (m, x) ← m.own x
    return (← m.edit x fun ws => (ws ++ [w], []), x)
  own := Mem.own
  share := Mem.share
  swap := Mem.swap
  collect := Mem.collect

/-! ## Runs -/

/-- What a run shows and reads. -/
structure World where
  out : List Tree := []
  input : List Int64 := []
deriving DecidableEq, Repr

/-- A call that hasn't returned: where it is, its registers, and where what it returns goes. -/
structure Frame (α : Type) where
  fn : Nat
  pc : Nat
  regs : List α
  rets : List Var

/-- A state of a run, its innermost call first. A run has ended when no call is left. -/
structure State (M α : Type) where
  mem : M
  frames : List (Frame α)
  world : World

variable {M α : Type} [Inhabited α] (O : Ops M α)

/-- The register `d` given `w`, once what it held is released. -/
def setReg (m : M) (rs : List α) (d : Var) (w : α) : Except Stop (M × List α) := do
  return (← O.drop m [look rs d], put rs d w)

/-- The registers `ds` given the words `ws`. What has no register is released. -/
def setRegs (m : M) (rs : List α) : List Var → List α → Except Stop (M × List α)
  | d :: ds, w :: ws => do
    let (m, rs) ← setReg O m rs d w
    setRegs m rs ds ws
  | [], ws => do return (← O.drop m ws, rs)
  | _, [] => .ok (m, rs)

/-- Copies of what the registers `xs` hold. -/
def copyAll (rs : List α) : M → List Var → Except Stop (M × List α)
  | m, [] => .ok (m, [])
  | m, x :: xs => do
    let (m, w) ← O.copy m (look rs x)
    let (m, ws) ← copyAll rs m xs
    return (m, w :: ws)

omit [Inhabited α] in
/-- What the registers `xs` hold, taken out of them. -/
def takeAll [Inhabited α] (rs : List α) : List Var → List α × List α
  | [] => ([], rs)
  | x :: xs => ((look rs x) :: (takeAll (put rs x default) xs).1, (takeAll (put rs x default) xs).2)

/-- The numbers that the registers `xs` hold. -/
def nums (rs : List α) : List Var → Except Stop (List Int64)
  | [] => .ok []
  | x :: xs => do return (← O.toNum (look rs x)) :: (← nums rs xs)

/-- The values that the registers `xs` stand for. -/
def reads (m : M) (rs : List α) : List Var → Except Stop (List Tree)
  | [] => .ok []
  | x :: xs => do return (← O.whole m (look rs x)) :: (← reads m rs xs)

mutual

/-- A word for a tree, whose objects are new. -/
def build (m : M) : Tree → M × α
  | .num n => (m, O.num n)
  | .node ts => O.node (builds m ts).1 (builds m ts).2

def builds (m : M) : List Tree → M × List α
  | [] => (m, [])
  | t :: ts => ((builds (build m t).1 ts).1, (build m t).2 :: (builds (build m t).1 ts).2)

end

/-- What an instruction does to the innermost call `f`, whose callers are `fs`. -/
def exec (i : Instr) (m : M) (f : Frame α) (fs : List (Frame α)) (wd : World) :
    Except Stop (State M α) :=
  let next (r : M × List α) : State M α := ⟨r.1, { f with pc := f.pc + 1, regs := r.2 } :: fs, wd⟩
  match i with
  | .num d n => do return next (← setReg O m f.regs d (O.num n))
  | .op d g xs => do
    let n ← panics (g (← nums O f.regs xs))
    return next (← setReg O m f.regs d (O.num n))
  | .compute d g xs => do
    let r ← panics (g (← reads O m f.regs xs))
    return next (← setReg O (build O m r).1 f.regs d (build O m r).2)
  | .copy d x => do
    let (m, w) ← O.copy m (look f.regs x)
    return next (← setReg O m f.regs d w)
  | .move d x => do return next (← setReg O m (put f.regs x default) d (look f.regs x))
  | .node d xs => do
    let (m, ws) ← copyAll O f.regs m xs
    return next (← setReg O (O.node m ws).1 f.regs d (O.node m ws).2)
  | .rebuild d x xs => do
    let (m, ws) ← copyAll O f.regs m xs
    let (m, w) ← O.rebuild m (look f.regs x) ws
    return next (← setReg O m (put f.regs x default) d w)
  | .part d x i => do
    let n ← O.toNum (look f.regs i)
    let (m, w) ← O.part m (look f.regs x) n
    return next (← setReg O m f.regs d w)
  | .len d x => do
    let n ← O.len m (look f.regs x)
    return next (← setReg O m f.regs d (O.num n))
  | .set x i y => do
    let n ← O.toNum (look f.regs i)
    let (m, w) ← O.copy m (look f.regs y)
    let (m, w) ← O.set m (look f.regs x) n w
    return next (m, put f.regs x w)
  | .push x y => do
    let (m, w) ← O.copy m (look f.regs y)
    let (m, w) ← O.push m (look f.regs x) w
    return next (m, put f.regs x w)
  | .own x => do
    let (m, w) ← O.own m (look f.regs x)
    return next (m, put f.regs x w)
  | .share d x => do
    let (m, w) ← O.copy m (look f.regs x)
    return next (← setReg O (O.share m w).1 f.regs d (O.share m w).2)
  | .swap x y =>
    if x = y then .error .stuck
    else do
      let (m, w) ← O.swap m (look f.regs x) (look f.regs y)
      return next (m, put f.regs y w)
  | .print x => do
    let v ← O.whole m (look f.regs x)
    return { next (m, f.regs) with world := { wd with out := wd.out ++ [v] } }
  | .input d => do
    return { next (← setReg O m f.regs d (O.num (wd.input.headD 0))) with
      world := { wd with input := wd.input.tail } }
  | .jump l => .ok ⟨m, { f with pc := l } :: fs, wd⟩
  | .branch x l => do
    let n ← O.toNum (look f.regs x)
    return ⟨m, { f with pc := if n = 0 then f.pc + 1 else l } :: fs, wd⟩
  | .call g xs ys =>
    .ok ⟨m, ⟨g, 0, (takeAll f.regs xs).1, ys⟩ ::
      { f with pc := f.pc + 1, regs := (takeAll f.regs xs).2 } :: fs, wd⟩
  | .ret xs => do
    let m ← O.drop m (takeAll f.regs xs).2
    match fs with
    | [] => return ⟨← O.drop m (takeAll f.regs xs).1, [], wd⟩
    | f' :: fs =>
      let (m, rs) ← setRegs O m f'.regs f.rets (takeAll f.regs xs).1
      return ⟨m, { f' with regs := rs } :: fs, wd⟩

/-- A step of the program `P`. A run that has ended stays as it is. -/
def step (P : Prog) (s : State M α) : Except Stop (State M α) :=
  match s.frames with
  | [] => .ok s
  | f :: fs =>
    match P[f.fn]? >>= (·[f.pc]?) with
    | none => .error .stuck
    | some i => exec O i s.mem f fs s.world

/-- A run of `n` steps, with a collection before each step that the schedule names: why it stopped,
if it did, and the state where it is. -/
def run (P : Prog) (sched : Nat → Bool) : Nat → State M α → Option Stop × State M α
  | 0, s => (none, s)
  | n + 1, s =>
    let s := if sched n then { s with mem := O.collect s.mem } else s
    match step O P s with
    | .ok s => run P sched n s
    | .error e => (some e, s)

/-- Where a program starts: in its first function, with an input. -/
def start (m : M) (input : List Int64) : State M α := ⟨m, [⟨0, 0, [], []⟩], ⟨[], input⟩⟩

/-- What a run shows: why it stopped, whether it has ended, and its output and what it left of the
input. -/
def shown (r : Option Stop × State M α) : Option Stop × Bool × World :=
  (r.1, r.2.frames.isEmpty, r.2.world)

/-- What a program shows after `n` steps, by what it means. -/
def means (P : Prog) (n : Nat) (input : List Int64) : Option Stop × Bool × World :=
  shown (run byValue P (fun _ => false) n (start [] input))

/-- A program's run over the counted heap. -/
def runs (P : Prog) (sched : Nat → Bool) (n : Nat) (input : List Int64) :
    Option Stop × State Mem Word :=
  run counted P sched n (start ⟨[], [], []⟩ input)

end Counts

end Stilt
