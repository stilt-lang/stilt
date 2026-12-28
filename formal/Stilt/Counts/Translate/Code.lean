import Stilt.Counts.Translate.Read

/-!
# From the calculus to the machine

`compile` translates a program of the calculus (`Stilt.Syntax`) to one of registers, jumps and
calls, or gives nothing for a program outside the fragment it knows: integers of every type,
`bool`, `()`, strings, tuples, records, variants and lists; `let`, `var` and assignments of a
variable or of a part of one, at any depth; `if`, `match` without guards, loops, `break`,
`continue` and `return`; calls of functions without type parameters, whose arguments are values or
whole `inout` variables; `print`; and panics.

An expression at the register `r` leaves its value there. An element or the length of a variable's
list is read from the variable's own register, when the index is made of variables and numbers.
An expression changes no register under `r` but those of the variables that it assigns. A write to a
part takes the values on its way out of what holds them, so that nothing else holds the part, and
puts them back. An `inout` argument moves to the callee, which gives it back when it returns. The
last use of a variable copies the reference, as any other read does.

A tuple, a record and a variant are objects here, a variant's with its position in its type first.
In a build they are values of several words, and make no object. An operation of strings, a
comparison of values that aren't numbers, and `show` are one instruction each, which reads its
operands whole and gives a new object. A string literal makes an object each time that it runs; in a
build it is one constant, which no count holds.

Missing from builds.same-meaning: what `compile` refuses, which its documentation lists, and a
program that doesn't end, of which nothing is said.
-/

namespace Stilt

namespace Counts

namespace Translate

/-! ## Operations -/

/-- What an operation does with its operands, in registers from `r` on. -/
inductive OpCode where
  | node
  /-- An operation that reads and gives numbers. -/
  | nums (g : List Int64 → Except PanicKind Int64)
  /-- An operation that reads its operands whole, and gives a new value. -/
  | whole (g : List Tree → Except PanicKind Tree)
  | print (newline : Bool)
  | len
  | push
  | fail (kind : PanicKind)

/-- The types that the operands of an operation may have when it gives a value of the type `τ`. The
bounds of a range have the type of its elements, which nothing else says of two literals. -/
def hinted (o : Op) (gs : List Ty) (τ : Ty) : List Ty :=
  match o, τ with
  | .list (.range _), .list (.int k) => [.int k, .int k]
  | _, _ => gs

/-- The code of an operation of the fragment that gives a value of the type `τ`, with the types of
its operands. `gs` are the types that they may have. -/
def opSig (D : Decls) (o : Op) (gs : List Ty) (τ : Ty) : Option (List Ty × OpCode) :=
  match o, τ with
  | .tuple, .tuple τs => some (τs, .node)
  | .world (.write false newline), .unit => some ([.str], .print newline)
  | .list .len, .int .i64 => match gs with
    | [.list σ] => some ([.list σ], .len)
    | _ => none
  | .list .push, .list σ => some ([.list σ, σ], .push)
  | .panic k, _ => some (gs, .fail k)
  | o, τ => do
    let (τs, σ) ← wholeSig (hinted o gs τ) o
    ensure (σ = τ) (some (τs, if (τ :: τs).all number then .nums (counting D o τs)
      else .whole (applied D o τs)))

/-- Empties the `n` registers after `r`. -/
def clears (r n : Nat) : List Instr := (List.range' (r + 1) n).map fun x => .num x 0

/-- The instructions of an operation on the `n` registers from `r` on, which leave its value in
`r`. -/
def OpCode.instrs (r n : Nat) : OpCode → List Instr
  | .node => .node r (List.range' r n) :: clears r n
  | .nums g => [.op r g (List.range' r n)]
  | .whole g => [.compute r g (List.range' r n)]
  | .print newline => .print r :: ((if newline then [.num r 10, .print r] else []) ++ [.num r 0])
  | .len => [.len r r]
  | .push => [.push r (r + 1), .num (r + 1) 0]
  | .fail k => [.op r (fun _ => .error k) []]

/-! ## Reads of a variable where it is -/

/-- Whether an operation reads and changes nothing but its operands. -/
def silent : Op → Bool
  | .world _ => false
  | _ => true

mutual

/-- Whether an expression is made of variables, integers and operations that change nothing. -/
def still : Expr → Bool
  | .var _ | .move _ | .int _ => true
  | .op o es => silent o && stills es
  | _ => false

def stills : List Expr → Bool
  | [] => true
  | e :: es => still e && stills es

end

/-- The register of an expression that is a variable of the type `τ`. -/
def direct : Expr → Ty → Slots → Option Nat
  | .var x, τ, Γ | .move x, τ, Γ => (Γ.lookup x).bind fun s => ensure (s.type = τ) (some s.reg)
  | _, _, _ => none

/-- The register of the variable that `xs[i]` reads an element of the type `τ` of where it is. -/
def readAt (e i : Expr) (τ : Ty) (Γ : Slots) : Option Nat :=
  ensure (still i = true) (direct e (.list τ) Γ)

/-- The register of the variable that `xs.len()` reads where it is. -/
def lenAt (D : Decls) : Op → List Expr → Slots → Option Nat
  | .list .len, [e], Γ => match guess D e Γ with
    | .list σ => direct e (.list σ) Γ
    | _ => none
  | _, _, _ => none

/-! ## Patterns -/

/-- 0 for the number `k`, and 1 for any other. -/
def differs (k : Int64) : List Int64 → Except PanicKind Int64
  | [n] => .ok (if n = k then 0 else 1)
  | _ => .ok 1

/-- 0 for the string `s`, and 1 for any other. -/
def another (s : String) : List Tree → Except PanicKind Tree
  | [t] => .ok (if t = .node (bytes s) then 0 else 1)
  | _ => .ok 1

/-- Whether an integer is one of a type of integers. -/
def fits : Ty → Int → Bool
  | .int k, n => decide (k.Contains n)
  | _, _ => false

variable (D : Decls)

mutual

/-- The code that matches a pattern on the value of the type `σ` in the register `q`, with the types
of what it binds. When it matches, the parts that it binds are in the registers from `b` on, and the
code ends; otherwise it jumps to `fail`. It uses the registers from `t` on. -/
def pat : Pattern → Ty → Nat → Nat → Nat → Nat → Nat → Option (List Instr × List Ty)
  | .wild, _, _, _, _, _, _ => some ([], [])
  | .bind _, σ, q, b, _, _, _ => some ([.copy b q], [σ])
  | .int n, σ, q, _, t, _, fail => ensure (fits σ n = true)
    (some ([.op t (differs (.ofInt n)) [q], .branch t fail], []))
  | .str s, σ, q, _, t, _, fail => ensure (σ = .str)
    (some ([.compute t (another s) [q], .branch t fail], []))
  | .bool b, σ, q, _, t, _, fail => ensure (σ = .bool)
    (some ([.op t (differs (if b then 1 else 0)) [q], .branch t fail], []))
  | .unit, σ, _, _, _, _, _ => ensure (σ = .unit) (some ([], []))
  | .tuple ps, .tuple τs, q, b, t, pc, fail => pats ps τs 0 q b t pc fail
  | .record _ fps, σ, q, b, t, pc, fail => do
    let _ ← fieldsOf D σ
    fieldPats fps σ q b t pc fail
  | .variant _ C ps, σ, q, b, t, pc, fail => do
    let (k, τs) ← ctorAt D σ C
    let (c, ts) ← pats ps τs 1 q b t (pc + 4) fail
    some ([.num t 0, .part t q t, .op t (differs (.ofNat k)) [t], .branch t fail] ++ c, ts)
  -- The first alternative fails to the second instruction, which goes to the second alternative.
  | .or p p', σ, q, b, t, pc, fail => do
    let (c, ts) ← pat p σ q b t (pc + 2) (pc + 1)
    let (c', ts') ← pat p' σ q b t (pc + 2 + c.length + 1) fail
    ensure (ts = ts') (some ([.jump (pc + 2), .jump (pc + 2 + c.length + 1)] ++ c ++
      [.jump (pc + 2 + c.length + 1 + c'.length)] ++ c', ts))
  | .const _ p, σ, q, b, t, pc, fail => do
    let (c, ts) ← pat p σ q b t pc fail
    ensure (ts = []) (some (c, []))
  | _, _, _, _, _, _, _ => none

/-- The code that matches patterns on the parts of a value, the first at the position `i`. -/
def pats : List Pattern → List Ty → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (List Instr × List Ty)
  | [], [], _, _, _, _, _, _ => some ([], [])
  | p :: ps, τ :: τs, i, q, b, t, pc, fail => do
    let (c, ts) ← pat p τ t b (t + 1) (pc + 2) fail
    let (c', ts') ← pats ps τs (i + 1) q (b + ts.length) t (pc + 2 + c.length + 1) fail
    ensure (i < most)
      (some ([.num t (.ofNat i), .part t q t] ++ c ++ [.num t 0] ++ c', ts ++ ts'))
  | _, _, _, _, _, _, _, _ => none

/-- The code that matches the field patterns of a record. -/
def fieldPats : List (Name × Pattern) → Ty → Nat → Nat → Nat → Nat → Nat →
    Option (List Instr × List Ty)
  | [], _, _, _, _, _, _ => some ([], [])
  | (f, p) :: fps, σ, q, b, t, pc, fail => do
    let (i, τ) ← fieldAt D σ f
    let (c, ts) ← pat p τ t b (t + 1) (pc + 2) fail
    let (c', ts') ← fieldPats fps σ q (b + ts.length) t (pc + 2 + c.length + 1) fail
    some ([.num t (.ofNat i), .part t q t] ++ c ++ [.num t 0] ++ c', ts ++ ts')

end

/-- The variables that a pattern binds, the first in `b`, before those of `Γ`. -/
def binds : List Name → List Ty → Nat → Slots → Slots
  | x :: xs, τ :: τs, b, Γ => binds xs τs (b + 1) ((x, ⟨b, τ⟩) :: Γ)
  | _, _, _, Γ => Γ

/-! ## Expressions -/

/-- The number after another. -/
def after : List Int64 → Except PanicKind Int64
  | [n] => .ok (.ofInt (n.toInt + 1))
  | _ => .ok 0

/-- 1 when the first number is under the second. -/
def under : List Int64 → Except PanicKind Int64
  | [n, m] => .ok (if n.toInt < m.toInt then 1 else 0)
  | _ => .ok 0

/-- The head of a turn of a `for`, at the place `q`, which goes to `en` after the last element. The
list is in `r`, the position of its next element in `r + 1` and its length in `r + 2`, and the
element goes to `r + 3`. A `continue` goes to the first instruction, and a `break` to the
second. -/
def turnHead (q en r : Nat) : List Instr :=
  [.jump (q + 2), .jump en, .op (r + 1) after [r + 1], .op (r + 3) under [r + 1, r + 2],
    .branch (r + 3) (q + 6), .jump en, .part (r + 3) r (r + 1)]

/-- Writes the register `v` to the part of `q` whose `n` positions are in the registers from `r`
on. It uses the registers from `t` on. -/
def store : Nat → Nat → Nat → Nat → Nat → List Instr
  | 0, q, _, v, _ => [.move q v]
  | 1, q, r, v, _ => [.set q r v]
  | n + 2, q, r, v, t => [.part t q r, .num (t + 1) 0, .set q r (t + 1)] ++
    store (n + 1) t (r + 1) v (t + 1) ++ [.set q r t, .num t 0]

/-- The registers of a function's `inout` parameters, the first parameter in `i`. -/
def outsOf : List Param → Nat → List Nat
  | [], _ => []
  | p :: ps, i => if p.mode = .inout then i :: outsOf ps (i + 1) else outsOf ps (i + 1)

/-- The registers of a function's parameters, the first in `i`, before those of `acc`. -/
def slotsOf : List Param → Nat → Slots → Slots
  | [], _, acc => acc
  | p :: ps, i, acc => slotsOf ps (i + 1) ((p.name, ⟨i, p.type⟩) :: acc)

/-- The number of the machine's function for a function without type parameters, with its
declaration. -/
def fnAt (f : Name) : Option (Nat × FnDecl) := do
  let k ← D.fns.findIdx? (·.name == f)
  let d ← D.fns[k]?
  ensure (d.typeParams = [] ∧ d.rowParams = []) (some (k + 1, d))

/-- The function whose body is translated: the registers of its `inout` parameters, and the type of
what it returns. -/
structure Fn where
  outs : List Nat
  ret : Ty

variable (F : Fn)

mutual

/-- The code of an expression of the type `τ` at the place `pc`, which leaves its value in the
register `r`. `l` are the places where a `break` and a `continue` go. -/
def comp : Expr → Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | .var x, τ, Γ, r, _, _ => (direct (.var x) τ Γ).map fun p => [.copy r p]
  | .move x, τ, Γ, r, _, _ => (direct (.move x) τ Γ).map fun p => [.copy r p]
  | .int k, τ, _, r, _, _ => ensure (fits τ k = true) (some [.num r (.ofInt k)])
  | .bool b, τ, _, r, _, _ => ensure (τ = .bool) (some [.num r (if b then 1 else 0)])
  | .unit, τ, _, r, _, _ => ensure (τ = .unit) (some [.num r 0])
  | .record R args es, τ, Γ, r, l, pc => do
    let (_, fs) ← fieldsOf D (.record R args)
    let c ← compFields es fs Γ r l pc
    let xs ← fs.mapM fun f => (es.findIdx? (·.1 == f.1)).map (r + ·)
    ensure (τ = .record R args ∧ (fs.map (·.1)).Nodup)
      (some (c ++ .node r xs :: clears r es.length))
  | .variant T args C es, τ, Γ, r, l, pc => do
    let (k, τs) ← ctorAt D (.variant T args) C
    let c ← comps es τs Γ (r + 1) l (pc + 1)
    ensure (τ = .variant T args) (some (.num r (.ofNat k) :: c ++
      .node r (List.range' r (es.length + 1)) :: clears r es.length))
  | .list σ es, τ, Γ, r, l, pc => do
    let c ← comps es (List.replicate es.length σ) Γ r l pc
    ensure (τ = .list σ) (some (c ++ OpCode.instrs r es.length .node))
  | .op o es, τ, Γ, r, l, pc =>
    match lenAt D o es Γ with
    | some p => ensure (τ = .i64) (some [.len r p])
    | none => do
      let (τs, i) ← opSig D o (guesses D es Γ) τ
      let c ← comps es τs Γ r l pc
      some (c ++ i.instrs r es.length)
  | .index e i, τ, Γ, r, l, pc =>
    match readAt e i τ Γ with
    | some p => do
      let b ← comp i .i64 Γ r l pc
      some (b ++ [.part r p r])
    | none => do
      let a ← comp e (.list τ) Γ r l pc
      let b ← comp i .i64 Γ (r + 1) l (pc + a.length)
      some (a ++ b ++ [.part r r (r + 1)])
  | .field e f, τ, Γ, r, l, pc => do
    let (k, φ) ← fieldAt D (guess D e Γ) f
    let a ← comp e (guess D e Γ) Γ r l pc
    ensure (φ = τ) (some (a ++ [.num (r + 1) (.ofNat k), .part r r (r + 1)]))
  | .letIn x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e σ Γ r l pc
    let c ← comp b τ ((x, ⟨r, σ⟩) :: Γ) (r + 1) l (pc + a.length)
    some (a ++ c ++ [.move r (r + 1)])
  | .varIn x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e σ Γ r l pc
    let c ← comp b τ ((x, ⟨r, σ⟩) :: Γ) (r + 1) l (pc + a.length)
    some (a ++ c ++ [.move r (r + 1)])
  | .assign ⟨x, path⟩ e, τ, Γ, r, l, pc => do
    let s ← Γ.lookup x
    let (a, σ) ← compPath path s.type Γ r l pc
    let b ← comp e σ Γ (r + path.length) l (pc + a.length)
    ensure (τ = .unit) (some (a ++ b ++
      store path.length s.reg r (r + path.length) (r + path.length + 1) ++
      .num r 0 :: clears r path.length))
  | .seq e b, τ, Γ, r, l, pc => do
    let a ← comp e (guess D e Γ) Γ r l pc
    let c ← comp b τ Γ r l (pc + a.length)
    some (a ++ c)
  | .if c _ a b, τ, Γ, r, l, pc => do
    let cc ← comp c .bool Γ r l pc
    let cb ← comp b τ Γ r l (pc + cc.length + 1)
    let ca ← comp a τ Γ r l (pc + cc.length + 1 + cb.length + 1)
    some (cc ++ [.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca)
  | .match e _ arms, τ, Γ, r, l, pc => do
    let a ← comp e (guess D e Γ) Γ r l pc
    let b ← compArms arms (guess D e Γ) τ Γ r l (pc + a.length)
    some (a ++ b)
  -- A `continue` goes to the first instruction, and a `break` to the second. A `loop` that gives
  -- another type than `()` has no `break`.
  | .while c b, τ, Γ, r, l, pc => do
    let cc ← comp c .bool Γ r l (pc + 2)
    let cb ← comp b (guess D b Γ) Γ r (some (pc + 1), some pc) (pc + 2 + cc.length + 2)
    let e := pc + 2 + cc.length + 2 + cb.length + 1
    ensure (τ = .unit) (some ([.jump (pc + 2), .jump e] ++ cc ++
      [.branch r (pc + 2 + cc.length + 2), .jump e] ++ cb ++ [.jump pc] ++ [.num r 0]))
  | .loop b, τ, Γ, r, _, pc => do
    let cb ← comp b (guess D b Γ) Γ r (ensure (τ = .unit) (some (pc + 1)), some pc) (pc + 2)
    some ([.jump (pc + 2), .jump (pc + 2 + cb.length + 1)] ++ cb ++ [.jump pc] ++ [.num r 0])
  | .for x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e (.list σ) Γ r l pc
    let q := pc + a.length + 2
    let cb ← comp b (guess D b ((x, ⟨r + 3, σ⟩) :: Γ)) ((x, ⟨r + 3, σ⟩) :: Γ) (r + 4)
      (some (q + 1), some q) (q + 7)
    ensure (τ = .unit) (some (a ++ [.len (r + 2) r, .num (r + 1) (.ofInt (-1))] ++
      (turnHead q (q + 7 + cb.length + 1) r ++ cb ++ [.jump q]) ++ .num r 0 :: clears r 3))
  | .break, _, _, _, l, _ => l.1.map fun q => [.jump q]
  | .continue, _, _, _, l, _ => l.2.map fun q => [.jump q]
  | .return e, _, Γ, r, l, pc => do
    let a ← comp e F.ret Γ r l pc
    some (a ++ [.ret (r :: F.outs)])
  | .try e, τ, Γ, r, l, pc => comp e τ Γ r l pc
  | .form _ e, τ, Γ, r, l, pc => comp e τ Γ r l pc
  | .call (.fnRef f _ _) args _, τ, Γ, r, l, pc => do
    let (k, d) ← fnAt D f
    let (a, xs, ios) ← compArgs args d.params Γ r l pc
    ensure ((d.result = τ ∨ d.result = .never) ∧ ios.Nodup) (some (a ++ [.call k xs (r :: ios)]))
  | _, _, _, _, _, _ => none

/-- The code of expressions, whose values are left in the registers from `r` on. -/
def comps : List Expr → List Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | [], [], _, _, _, _ => some []
  | e :: es, τ :: τs, Γ, r, l, pc => do
    let a ← comp e τ Γ r l pc
    let b ← comps es τs Γ (r + 1) l (pc + a.length)
    some (a ++ b)
  | _, _, _, _, _, _ => none

/-- The code of a record literal's fields, in the order they are written, whose types `fs`
gives. -/
def compFields : List (Name × Expr) → List (Name × Ty) → Slots → Nat → Exits → Nat →
    Option (List Instr)
  | [], _, _, _, _, _ => some []
  | (f, e) :: es, fs, Γ, r, l, pc => do
    let τ ← fs.lookup f
    let a ← comp e τ Γ r l pc
    let b ← compFields es fs Γ (r + 1) l (pc + a.length)
    some (a ++ b)

/-- The code of the positions on the way to a part of a value of the type `σ`, which are left in the
registers from `r` on, with the part's type. -/
def compPath : List Projection → Ty → Slots → Nat → Exits → Nat →
    Option (List Instr × Ty)
  | [], σ, _, _, _, _ => some ([], σ)
  | .field f :: path, σ, Γ, r, l, pc => do
    let (k, φ) ← fieldAt D σ f
    let (b, τ) ← compPath path φ Γ (r + 1) l (pc + 1)
    some (.num r (.ofNat k) :: b, τ)
  | .index i :: path, .list σ, Γ, r, l, pc => do
    let a ← comp i .i64 Γ r l pc
    let (b, τ) ← compPath path σ Γ (r + 1) l (pc + a.length)
    some (a ++ b, τ)
  | _, _, _, _, _, _ => none

/-- The code of the arms of a `match` on the value of the type `σ` in the register `r`. An arm whose
pattern doesn't match goes to the second instruction, which goes to the next arm. -/
def compArms : List Arm → Ty → Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | [], _, _, _, _, _, _ => some []
  | ⟨p, xs, none, body⟩ :: arms, σ, τ, Γ, r, l, pc => do
    let (c, ts) ← pat D p σ r (r + 1) (r + 1 + xs.length) (pc + 2) (pc + 1)
    let b ← comp body τ (binds xs ts (r + 1) Γ) (r + 1 + xs.length) l (pc + 2 + c.length + 1)
    let next := pc + 2 + c.length + 1 + b.length + 1 + xs.length + 1
    let rest ← compArms arms σ τ Γ r l next
    ensure (ts.length = xs.length) (some ([.jump (pc + 2), .jump next] ++ c ++ [.num r 0] ++ b ++
      [.move r (r + 1 + xs.length)] ++ clears r xs.length ++ [.jump (next + rest.length)] ++ rest))
  | _, _, _, _, _, _, _ => none

/-- The code of a call's arguments, the registers that it passes, and those of its `inout` ones. A
value is left in the register of its position, from `r` on. -/
def compArgs : List Arg → List Param → Slots → Nat → Exits → Nat →
    Option (List Instr × List Nat × List Nat)
  | [], [], _, _, _, _ => some ([], [], [])
  | .value e :: as, p :: ps, Γ, r, l, pc => do
    let a ← comp e p.type Γ r l pc
    let (b, xs, ios) ← compArgs as ps Γ (r + 1) l (pc + a.length)
    some (a ++ b, r :: xs, ios)
  | .inout ⟨x, []⟩ :: as, p :: ps, Γ, r, l, pc => do
    let q ← direct (.var x) p.type Γ
    let (b, xs, ios) ← compArgs as ps Γ (r + 1) l pc
    some (b, q :: xs, q :: ios)
  | _, _, _, _, _, _ => none

end

/-- The code of a function: its parameters are in its first registers, and it returns its value and
what its `inout` parameters hold. -/
def compFn (d : FnDecl) : Option (List Instr) := do
  let c ← comp D ⟨outsOf d.params 0, d.result⟩ d.body d.result (slotsOf d.params 0 [])
    d.params.length (none, none) 0
  ensure (d.params.map (·.name)).Nodup (some (c ++ [.ret (d.params.length :: outsOf d.params 0)]))

/-- The machine's program for a program of the calculus: `main`, then each of its functions.

It refuses these programs, which `Program.check` may accept:
* those that raise, handle an effect or perform one, with `print` apart, or write to the standard
  error;
* those with closures, functions used as values, or methods called through a trait;
* those that call a function with type parameters or row parameters;
* those with floats, maps, sets, `Shared` or views, or that read a value parameter;
* those that slice or sort a list, or insert to one or remove from one elsewhere than at its end;
* those with a `match` that has a guard, or a pattern of a list;
* those that pass a part of a variable to an `inout` parameter.

It refuses them even in a function that nothing calls. It also refuses a program that doesn't have
its types, as far as `comp` checks them, since the machine doesn't tell `()` from 0. -/
def compile (p : Program) : Option Prog := do
  let m ← comp p.decls ⟨[], .unit⟩ p.main .unit [] 0 (none, none) 0
  let fs ← p.decls.fns.mapM (compFn p.decls)
  some ((m ++ [.ret [0]]) :: fs)

end Translate

end Counts

end Stilt
