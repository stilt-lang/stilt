import Stilt.Counts.Machine
import Stilt.Semantics

/-!
# From the calculus to the machine

`compile` translates a program of the calculus (`Stilt.Syntax`) to one of registers, jumps and
calls, or gives nothing for a program outside the fragment it knows: `i64`, `bool`, `()`, tuples and
lists; `let`, `var` and assignments of a variable or of an element of one; `if`, loops, `break`,
`continue` and `return`; calls of functions without type parameters, whose arguments are values or
whole `inout` variables; `print` of an integer; and panics.

An expression at the register `r` leaves its value there. An element or the length of a variable's
list is read from the variable's own register, when the index is made of variables and numbers.
An expression changes no register under `r` but those of the variables that it assigns. An `inout`
argument moves to the callee, which gives it back when it returns, so nothing else holds it while
the callee writes to it. The last use of a variable copies the reference, as any other read does.

Missing from builds.same-meaning: raises, handlers, closures, records, variants, `match`, `for`,
strings, floats, maps, `Shared` and a write through two indexes, which `compile` refuses, and a
program that doesn't end, of which nothing is said.
-/

namespace Stilt

namespace Counts

namespace Translate

/-- The register of each variable in scope, the newest first. -/
abbrev Slots := List (Name × Nat)

/-- What an operation does with its operands, in registers from `r` on. -/
inductive OpCode where
  | node
  | nums (g : List Int64 → Except PanicKind Int64)
  /-- The operand as it is: an integer that is shown stays the integer until it is printed. -/
  | same
  | print
  | len
  | push
  | fail (kind : PanicKind)

/-- The code of an operation of the fragment. -/
def opCode : Op → Option OpCode
  | .tuple => some .node
  | .arith o .i64 => some <| .nums fun
    | [a, b] => match IntTy.i64.arith o a.toInt b.toInt with
      | .ok n => .ok (.ofInt n)
      | .error (.panic k) => .error k
      | .error .stuck => .ok 0
    | _ => .ok 0
  | .compare c _ => some <| .nums fun
    | [a, b] => .ok (if c.ints a.toInt b.toInt then 1 else 0)
    | _ => .ok 0
  | .not => some <| .nums fun
    | [a] => .ok (if a = 0 then 1 else 0)
    | _ => .ok 0
  | .showInt _ | .concat => some .same
  | .world (.write false true) => some .print
  | .list .len => some .len
  | .list .push => some .push
  | .panic k => some (.fail k)
  | _ => none

/-- Empties the `n` registers after `r`. -/
def clears (r n : Nat) : List Instr := (List.range' (r + 1) n).map fun x => .num x 0

/-- The instructions of an operation on the `n` registers from `r` on, which leave its value in
`r`. -/
def OpCode.instrs (r n : Nat) : OpCode → Option (List Instr)
  | .node => some (.node r (List.range' r n) :: clears r n)
  | .nums g => some [.op r g (List.range' r n)]
  | .same => if n = 1 then some [] else none
  | .print => if n = 1 then some [.print r, .num r 0] else none
  | .len => if n = 1 then some [.len r r] else none
  | .push => if n = 2 then some [.push r (r + 1), .num (r + 1) 0] else none
  | .fail k => some [.op r (fun _ => .error k) []]

/-- Whether an operation reads and gives numbers. -/
def numeric : Op → Bool
  | .arith _ .i64 | .compare _ _ | .not => true
  | _ => false

mutual

/-- Whether an expression is made of variables, literals and operations on numbers, so that it
changes no variable. -/
def still : Expr → Bool
  | .var _ | .move _ | .int _ => true
  | .op o es => numeric o && stills es
  | _ => false

def stills : List Expr → Bool
  | [] => true
  | e :: es => still e && stills es

end

/-- The register of an expression that is a variable. -/
def direct : Expr → Slots → Option Nat
  | .var x, Γ | .move x, Γ => Γ.lookup x
  | _, _ => none

/-- The register of the variable that `xs[i]` reads an element of where it is. -/
def readAt (e i : Expr) (Γ : Slots) : Option Nat := if still i then direct e Γ else none

/-- The register of the variable that `xs.len()` reads where it is. -/
def lenAt : Op → List Expr → Slots → Option Nat
  | .list .len, [e], Γ => direct e Γ
  | _, _, _ => none

/-- The position that a tuple's field names. -/
def fieldAt (f : Name) : Option Nat := (List.range 16).find? fun i => tupleField i == f

/-- The registers of a function's `inout` parameters, the first parameter in `i`. -/
def outsOf : List Param → Nat → List Nat
  | [], _ => []
  | p :: ps, i => if p.mode = .inout then i :: outsOf ps (i + 1) else outsOf ps (i + 1)

/-- The registers of a function's parameters, the first in `i`, before those of `acc`. -/
def slotsOf : List Param → Nat → Slots → Slots
  | [], _, acc => acc
  | p :: ps, i, acc => slotsOf ps (i + 1) ((p.name, i) :: acc)

/-- The number of the machine's function for a function without type parameters. -/
def fnAt (D : Decls) (f : Name) : Option Nat :=
  match D.fns.findIdx? (·.name == f) with
  | some k => match D.fns[k]? with
    | some d => if d.typeParams.isEmpty && d.rowParams.isEmpty then some (k + 1) else none
    | none => none
  | none => none

variable (D : Decls) (outs : List Nat)

mutual

/-- The code of an expression at the place `pc`, which leaves its value in the register `r`. `outs`
are the registers of the function's `inout` parameters, and `l` the places where a `break` and a
`continue` go. -/
def comp : Expr → Slots → Nat → Option (Nat × Nat) → Nat → Option (List Instr)
  | .var x, Γ, r, _, _ | .move x, Γ, r, _, _ => (Γ.lookup x).map fun p => [.copy r p]
  | .int k, _, r, _, _ => if IntTy.i64.Contains k then some [.num r (.ofInt k)] else none
  | .bool b, _, r, _, _ => some [.num r (if b then 1 else 0)]
  | .unit, _, r, _, _ => some [.num r 0]
  | .list _ es, Γ, r, l, pc => do
    let c ← comps es Γ r l pc
    let i ← OpCode.instrs r es.length .node
    some (c ++ i)
  | .op o es, Γ, r, l, pc =>
    match lenAt o es Γ with
    | some p => some [.len r p]
    | none => do
      let c ← comps es Γ r l pc
      let i ← opCode o >>= OpCode.instrs r es.length
      some (c ++ i)
  | .index e i, Γ, r, l, pc =>
    match readAt e i Γ with
    | some p => do
      let b ← comp i Γ r l pc
      some (b ++ [.part r p r])
    | none => do
      let a ← comp e Γ r l pc
      let b ← comp i Γ (r + 1) l (pc + a.length)
      some (a ++ b ++ [.part r r (r + 1)])
  | .field e f, Γ, r, l, pc => do
    let k ← fieldAt f
    let a ← comp e Γ r l pc
    some (a ++ [.num (r + 1) (.ofNat k), .part r r (r + 1)])
  | .letIn x _ e b, Γ, r, l, pc | .varIn x _ e b, Γ, r, l, pc => do
    let a ← comp e Γ r l pc
    let c ← comp b ((x, r) :: Γ) (r + 1) l (pc + a.length)
    some (a ++ c ++ [.move r (r + 1)])
  | .assign ⟨x, []⟩ e, Γ, r, l, pc => do
    let p ← Γ.lookup x
    let a ← comp e Γ r l pc
    some (a ++ [.move p r])
  | .assign ⟨x, [.index i]⟩ e, Γ, r, l, pc => do
    let p ← Γ.lookup x
    let a ← comp i Γ r l pc
    let b ← comp e Γ (r + 1) l (pc + a.length)
    some (a ++ b ++ [.set p r (r + 1), .num r 0, .num (r + 1) 0])
  | .seq e b, Γ, r, l, pc => do
    let a ← comp e Γ r l pc
    let c ← comp b Γ r l (pc + a.length)
    some (a ++ c)
  | .if c _ a b, Γ, r, l, pc => do
    let cc ← comp c Γ r l pc
    let cb ← comp b Γ r l (pc + cc.length + 1)
    let ca ← comp a Γ r l (pc + cc.length + 1 + cb.length + 1)
    some (cc ++ [.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca)
  -- A `continue` goes to the first instruction, and a `break` to the second.
  | .while c b, Γ, r, l, pc => do
    let cc ← comp c Γ r l (pc + 2)
    let cb ← comp b Γ r (some (pc + 1, pc)) (pc + 2 + cc.length + 2)
    let e := pc + 2 + cc.length + 2 + cb.length + 1
    some ([.jump (pc + 2), .jump e] ++ cc ++ [.branch r (pc + 2 + cc.length + 2), .jump e] ++ cb ++
      [.jump pc] ++ [.num r 0])
  | .loop b, Γ, r, _, pc => do
    let cb ← comp b Γ r (some (pc + 1, pc)) (pc + 2)
    some ([.jump (pc + 2), .jump (pc + 2 + cb.length + 1)] ++ cb ++ [.jump pc] ++ [.num r 0])
  | .break, _, _, l, _ => l.map fun q => [.jump q.1]
  | .continue, _, _, l, _ => l.map fun q => [.jump q.2]
  | .return e, Γ, r, l, pc => do
    let a ← comp e Γ r l pc
    some (a ++ [.ret (r :: outs)])
  | .try e, Γ, r, l, pc | .form _ e, Γ, r, l, pc => comp e Γ r l pc
  | .call (.fnRef f _ _) args _, Γ, r, l, pc => do
    let k ← fnAt D f
    let (a, xs, ios) ← compArgs args Γ r l pc
    if ios.Nodup then some (a ++ [.call k xs (r :: ios)]) else none
  | _, _, _, _, _ => none

/-- The code of expressions, whose values are left in the registers from `r` on. -/
def comps : List Expr → Slots → Nat → Option (Nat × Nat) → Nat → Option (List Instr)
  | [], _, _, _, _ => some []
  | e :: es, Γ, r, l, pc => do
    let a ← comp e Γ r l pc
    let b ← comps es Γ (r + 1) l (pc + a.length)
    some (a ++ b)

/-- The code of a call's arguments, the registers that it passes, and those of its `inout` ones. A
value is left in the register of its position, from `r` on. -/
def compArgs : List Arg → Slots → Nat → Option (Nat × Nat) → Nat →
    Option (List Instr × List Nat × List Nat)
  | [], _, _, _, _ => some ([], [], [])
  | .value e :: as, Γ, r, l, pc => do
    let a ← comp e Γ r l pc
    let (b, xs, ios) ← compArgs as Γ (r + 1) l (pc + a.length)
    some (a ++ b, r :: xs, ios)
  | .inout ⟨x, []⟩ :: as, Γ, r, l, pc => do
    let p ← Γ.lookup x
    let (b, xs, ios) ← compArgs as Γ (r + 1) l pc
    some (b, p :: xs, p :: ios)
  | .inout ⟨_, _ :: _⟩ :: _, _, _, _, _ => none

end

/-- The code of a function: its parameters are in its first registers, and it returns its value and
what its `inout` parameters hold. -/
def compFn (d : FnDecl) : Option (List Instr) :=
  if (d.params.map (·.name)).Nodup then
    (comp D (outsOf d.params 0) d.body (slotsOf d.params 0 []) d.params.length none 0).map
      (· ++ [.ret (d.params.length :: outsOf d.params 0)])
  else none

/-- The machine's program for a program of the calculus: `main`, then each of its functions. -/
def compile (p : Program) : Option Prog := do
  let m ← comp p.decls [] p.main [] 0 none 0
  let fs ← p.decls.fns.mapM (compFn p.decls)
  some ((m ++ [.ret [0]]) :: fs)

end Translate

end Counts

end Stilt
