import Stilt.Check.ExprEq
import Stilt.Counts.Translate.Code
import Stilt.Free

/-!
# Loops, stores and functions, in instructions

The pieces of code that `comp` puts together. A function value holds the number of a function of the
machine, then what it captured. The machine only calls a function by its number, so a call of a
value tests the numbers of the functions of its type, one after another. A build jumps to the
function's address instead.
-/

namespace Stilt

namespace Counts

namespace Translate

variable (D : Known)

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

/-! ## Function values -/

/-- The position after `main` of the function of a closure literal, in the program's table. -/
def lamAt (L : Lam) : Option Nat :=
  (D.lams.findIdx? fun M => decide (M.params = L.params ∧ M.result = L.result ∧ M.row = L.row ∧
    M.caps = L.caps) && (Check.sameExpr M.body L.body).isSome).map (D.fns.length + ·)

/-- The machine's function of a closure literal among these slots, and the slots that it
captures. -/
def lamIn (ps : List Param) (σ : Ty) (ρ : Row) (b : Expr) (Γ : Slots) : Lam × Slots :=
  let cs := captureOf ps b Γ
  (⟨ps, σ, ρ, b, cs.map fun p => (p.1, p.2.type)⟩, cs)

/-- Copies registers to those from `r` on. -/
def copies : List Nat → Nat → List Instr
  | [], _ => []
  | q :: qs, r => .copy r q :: copies qs (r + 1)

/-- The slots of what a function captured, the first in the register `i`. -/
def capSlots : List (Name × Ty) → Nat → Slots
  | [], _ => []
  | (x, σ) :: cs, i => (x, ⟨i, σ⟩) :: capSlots cs (i + 1)

/-- Reads the `m` parts of `r` that come after the one at `i` to the registers from `t + 1 + i` on.
It uses the register `t`. -/
def loads (r t : Nat) : Nat → Nat → List Instr
  | _, 0 => []
  | i, m + 1 => .num t (.ofNat (i + 1)) :: .part (t + 1 + i) r t :: loads r t (i + 1) m

/-- Calls the function whose number is in `t`, one of those at the positions of `cs`, with what the
value in `r` captured and the arguments `xs`. The result goes to `r + 1`, and the code to `en`. -/
def dispatch (r t : Nat) (xs ios : List Nat) (en : Nat) : List (Lam × Nat) → Nat → List Instr
  | [], _ => []
  | (L, k) :: cs, q =>
    let next := q + (2 + 2 * L.caps.length + 2)
    ([.op (t + 1) (differs (.ofNat (k + 1))) [t], .branch (t + 1) next] ++
      loads r (t + 1) 0 L.caps.length ++
      [.call (k + 1) (List.range' (t + 2) L.caps.length ++ xs) ((r + 1) :: ios), .jump en]) ++
        dispatch r t xs ios en cs next

/-- The functions of a type, with their positions. -/
def callees (ps : List (Mode × Ty)) (σ : Ty) : List (Lam × Nat) :=
  D.codes.zipIdx.filter fun p => decide (p.1.params.map Param.sig = ps ∧ p.1.result = σ)

/-- Parameters of these modes and types. -/
def paramsOf (ps : List (Mode × Ty)) : List Param := ps.map fun p => ⟨p.1, "", p.2, none⟩

/-- The declared function that an expression names, with its number. -/
def named : Expr → Option (Nat × FnDecl)
  | .fnRef f _ _ => fnAt D f
  | _ => none

end Translate

end Counts

end Stilt
