import Stilt.Sharing.Eval

/-!
# Every small program, with shared storage

`stilt-sharing` runs every program of a few small sizes twice: with copies, and in the model where a
copy shares the storage it copies and a write copies first only where the inference calls it shared
(modes.shared-writes, `Stilt.Sharing`). It fails when the two print different texts: a write that
the inference calls `unique` then reached what another binding read after it.

It is a test of the inference, not a proof. It covers what is in these programs: lists, lists of
lists and pairs of lists; `let`, `var` and assignments of a whole, of an element and of a field;
closures that capture a list; calls with an `inout` list; blocks, and loops of two turns. Each
program ends by printing a number of one of the bindings in scope, so for most writes some program
reads nothing after them, and some program reads each binding that may hold the same storage.

To show that it can fail, it also runs each program with every write called `unique`, and counts
those that print something else. It fails for a size that has none.
-/

open Stilt

namespace Small

/-- What a binding holds: a list, a list of lists, a pair of lists, or a closure that prints the
first number of a list that it captures. -/
inductive Kind where
  | ints | lists | pair | reader
  deriving DecidableEq

structure Var where
  name : Name
  kind : Kind
  writable : Bool

def intList : Ty := .list .i64

def Kind.type : Kind → Ty
  | .ints => intList
  | .lists => .list intList
  | .pair => .tuple [intList, intList]
  | .reader => .fn [] .unit { Row.pure with io := true }

def first (e : Expr) : Expr := .index e (.int 0)

def print (e : Expr) : Expr := .op (.world (.write false true)) [.op (.showInt .i64) [e]]

/-- What a statement is: a binding of a value, whose scope is what follows, or an expression. Each
has its text. -/
inductive Stmt where
  | bind (kind : Kind) (writable : Bool) (value : Expr) (text : String)
  | act (e : Expr) (text : String)

/-- The lists that a binding holds, each as a place, with its text. -/
def Var.places (v : Var) : List (List Projection × String) :=
  match v.kind with
  | .ints => [([], v.name)]
  | .lists => [([.index (.int 0)], s!"{v.name}[0]")]
  | .pair => [0, 1].map fun i => ([.field (tupleField i)], s!"{v.name}.{i}")
  | .reader => []

def place (x : Name) (path : List Projection) : Expr :=
  path.foldl (init := .var x) fun e p =>
    match p with | .field f => .field e f | .index i => .index e i

/-- Prints the first number of each list that a binding holds, or calls it. -/
def Var.reads (v : Var) : List (Expr × String) :=
  if v.kind = .reader then [(.call (.var v.name) [] .unit, s!"{v.name}()")]
  else v.places.map fun (path, text) => (print (first (place v.name path)), s!"print {text}[0]")

/-- Every statement with the bindings `vs` in scope, which writes `k` when it writes a number. With
`calls`, `shift(inout x, y)` is one, which writes the first number of `x`, then prints that of
`y`; and a closure that captures a list is a value. -/
def stmts (calls : Bool) (vs : List Var) (k : Nat) : List Stmt := Id.run do
  let mut out : List Stmt := []
  let lists := vs.flatMap fun v => v.places.map fun (path, text) => (v, path, text)
  for w in [false, true] do
    for v in vs do
      if v.kind matches .lists | .pair then out := out ++ [.bind v.kind w (.var v.name) v.name]
    for (v, path, text) in lists do out := out ++ [.bind .ints w (place v.name path) text]
  for v in vs do
    if v.kind = .pair then
      for (u, path, text) in lists do
        if u.name != v.name then
          let e := place u.name path
          out := out ++ [.bind .pair true (.op .tuple [e, e]) s!"({text}, {text})"]
  if calls then
    for (v, path, text) in lists do
      if path.isEmpty then
        out := out ++ [.bind .reader false
          (.closure [] .unit { Row.pure with io := true } (print (first (.var v.name))))
          s!"|| print({text}[0])"]
  for (v, path, text) in lists do
    if v.writable then
      let elem := path ++ [.index (.int 0)]
      out := out ++ [.act (.assign ⟨v.name, elem⟩ (.int k)) s!"{text}[0] = {k}"]
      for (u, path', text') in lists do
        if text != text' then
          out := out ++ [.act (.assign ⟨v.name, path⟩ (place u.name path')) s!"{text} = {text'}"]
          if calls && v.name != u.name then
            out := out ++ [.act (.call (.fnRef "shift" [] [])
              [.inout ⟨v.name, path⟩, .value (place u.name path')] .unit)
              s!"shift(inout {text}, {text'})"]
  for v in vs do
    for u in vs do
      if v.writable && v.kind = u.kind && v.name != u.name && v.kind matches .lists | .pair then
        out := out ++ [.act (.assign ⟨v.name, []⟩ (.var u.name)) s!"{v.name} = {u.name}"]
    out := out ++ v.reads.map fun (e, text) => .act e text
  return out

/-- Gives `k` every program of `n` statements, after which `rest` comes, in the scope that they
leave, with the number of the bindings and of the statements before it. -/
partial def lines (calls : Bool) (vs : List Var) (at' : Nat) (n : Nat)
    (rest : List Var → Nat → (Expr → String → IO Unit) → IO Unit) (k : Expr → String → IO Unit) :
    IO Unit := do
  if n = 0 then rest vs at' k
  else for s in stmts calls vs (90 + at') do
    match s with
    | .act e text => lines calls vs (at' + 1) (n - 1) rest fun b t => k (.seq e b) s!"{text}; {t}"
    | .bind kind w e text =>
      let x := s!"v{at'}"
      lines calls (⟨x, kind, w⟩ :: vs) (at' + 1) (n - 1) rest fun b t =>
        k (if w then .varIn x kind.type e b else .letIn x kind.type e b)
          s!"{if w then "var" else "let"} {x} = {text}; {t}"

/-- The last statement: a read of each binding in scope. -/
def last (vs : List Var) (_ : Nat) (k : Expr → String → IO Unit) : IO Unit :=
  for v in vs do for (e, text) in v.reads do k e text

/-- The programs of a size: `before` statements, a block or a loop of two turns of `inside` ones, if
there are any, and `after` ones. -/
structure Size where
  kind : Kind
  calls : Bool
  before : Nat
  inside : Nat := 0
  loop : Bool := false
  after : Nat := 0

def Size.text (s : Size) : String :=
  let kind := match s.kind with
    | .ints => "a list" | .lists => "a list of lists" | .pair => "a pair of lists"
    | .reader => "a closure"
  let shape := if s.inside = 0 then s!"{s.before} statements"
    else s!"{s.before} before a {if s.loop then "loop" else "block"} of {s.inside}, {s.after} after"
  s!"{kind}{if s.calls then ", calls and closures" else ""}, {shape}"

/-- `fn shift(inout x: List<i64>, y: List<i64>) { x[0] = 80; print(y[0]) }`. -/
def shift : FnDecl :=
  ⟨"shift", [], [], [⟨.inout, "x", intList, none⟩, ⟨.let, "y", intList, none⟩], .unit,
    { Row.pure with io := true },
    .seq (.assign ⟨"x", [.index (.int 0)]⟩ (.int 80)) (print (first (.var "y"))), {}⟩

/-- Gives `k` every program of a size. -/
def Size.programs (s : Size) (k : Program → String → IO Unit) : IO Unit := do
  let list (n : Int) : Expr := .list .i64 [.int n]
  let value : Expr := match s.kind with
    | .lists => .list intList [list 1]
    | .pair => .op .tuple [list 1, list 2]
    | _ => list 1
  let kind := if s.kind = .reader then .ints else s.kind
  let vs : List Var := [⟨"a", kind, true⟩, ⟨"b", .ints, true⟩]
  let under : Expr := .op (.compare .lt .i64) [.var "i", .int 2]
  let next : Expr := .assign ⟨"i", []⟩ (.op (.arith .add .i64) [.var "i", .int 1])
  let give := fun (e : Expr) (text : String) =>
    let e := if s.loop then .varIn "i" .i64 (.int 0) e else e
    let main := .varIn "a" kind.type value (.varIn "b" intList (list 3) e)
    k ⟨⟨[], [], [shift], [], [], [], [], []⟩, main, { Row.pure with io := true }, {}, {}⟩ text
  if s.inside = 0 then lines s.calls vs 0 s.before last give
  else
    lines s.calls vs 0 s.before (k := give) fun vs n k =>
      lines s.calls vs n s.inside (fun _ _ k => if s.loop then k next "i += 1" else k .unit "")
        fun body text => lines s.calls vs (n + s.inside) s.after last fun rest text' =>
          if s.loop then k (.seq (.while under body) rest) s!"while i < 2 \{ {text} }; {text'}"
          else k (.seq body rest) s!"\{ {text}}; {text'}"

/-- More nested steps than any of the programs takes. -/
def fuel : Nat := 300

/-- What a program prints when the inference's verdicts are `names`, the bindings it calls
shared. -/
def shared (p : Program) (names : List Name) : Option String :=
  match (Sharing.eval p.decls names.contains fuel p.main (⟨[], #[]⟩, .start "")).leaveBody with
  | .done _ s => some s.2.out
  | _ => none

def copied (p : Program) : Option String :=
  match p.runCopy fuel with
  | .done _ s => some s.2.out
  | _ => none

/-- What the check counts: programs, those that print something else, and those that would if every
write were called `unique`. -/
structure Counts where
  programs : Nat := 0
  wrong : Nat := 0
  caught : Nat := 0

/-- Checks the programs of a size, and writes the first ones that print something else. -/
def Size.check (s : Size) : IO Counts := do
  let counts ← IO.mkRef ({} : Counts)
  s.programs fun p text => do
    let names := p.sharedNames
    let copies := copied p
    let same (names : List Name) : Bool := copies.isSome && shared p names == copies
    let right := same names
    let caught := !names.isEmpty && !same []
    counts.modify fun c =>
      ⟨c.programs + 1, c.wrong + if right then 0 else 1, c.caught + if caught then 1 else 0⟩
    if !right && (← counts.get).wrong ≤ 5 then
      IO.eprintln s!"copies print {repr copies}, shared storage {repr (shared p names)}, \
        with {names} shared: {text}"
  counts.get

def sizes (long : Bool) : List Size :=
  let more := if long then 1 else 0
  [⟨.lists, false, 3 + more, 0, false, 0⟩, ⟨.pair, false, 3, 0, false, 0⟩,
   ⟨.reader, true, 3 + more, 0, false, 0⟩,
   ⟨.lists, false, 1, 1 + more, true, 1⟩, ⟨.lists, false, 1, 2, false, more⟩,
   ⟨.pair, false, 1, 1, true, 1⟩, ⟨.pair, false, 1, 1 + more, false, 1⟩,
   ⟨.reader, true, 1, 1 + more, true, 1⟩, ⟨.reader, true, 1, 1 + more, false, 1⟩]

end Small

open Small

/-- `stilt-sharing [--long]`: the sizes of a check, or larger ones. -/
def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for s in sizes (args == ["--long"]) do
    let c ← s.check
    IO.println s!"{s.text}: {c.programs} programs, {c.wrong} print something else, \
      {c.caught} would with every write unique"
    if c.wrong > 0 || c.caught = 0 then failed := true
  if failed then
    IO.eprintln "stilt-sharing: programs print something else, or none of a size could"
    return 1
  return 0
