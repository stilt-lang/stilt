import Stilt.Counts.Translate.Read

/-!
# From the calculus to the machine

`compile` translates a program of the calculus (`Stilt.Syntax`) to one of registers, jumps and
calls, or gives nothing for a program outside the fragment it knows: integers of every type,
`bool`, `()`, strings, tuples, records, variants and lists; closures, and functions without type
parameters as values; `let`, `var` and assignments of a variable or of a part of one, at any depth;
`if`, `match` without guards, loops, `break`, `continue` and `return`; calls whose arguments are
values or whole `inout` variables; `print`; and panics.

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
def opSig (D : Known) (o : Op) (gs : List Ty) (τ : Ty) : Option (List Ty × OpCode) :=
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
def lenAt (D : Known) : Op → List Expr → Slots → Option Nat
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

variable (D : Known)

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

end Translate

end Counts

end Stilt
