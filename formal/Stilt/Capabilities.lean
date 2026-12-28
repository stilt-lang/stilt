import Stilt.Locks.Syntax
import Stilt.Syntax.Forms

/-!
# Capabilities

facts.capabilities: the eight capabilities below `io` (`Cap`) are facts of functions, inferred
as the implicit effects are. A function has the capabilities of the natives it names, of every
function it names, and of the bodies of the closure literals and handler literals it contains;
a call of a trait method names the impl's method, and recursive groups are solved as a fixed
point. Like `locks`, each is a fact of a function's own source (`Site.cap`, `Stilt.Locks.Syntax`),
which ignores types: it reads the names a body writes.

Of the natives of facts.capability-natives, the calculus has those of `console` that its world
performs, `print`, `eprint`, `write`, `ewrite`, `read_line`, `poll_line` and `read_all`
(`WorldOp.write`, `WorldOp.readLine` and `WorldOp.readAll`), and those of `spawn`, `task.spawn`
and `s.spawn`, which are forms (`Stilt.Typing.Tasks`). It has one native for each capability in the
place of the others (`WorldOp.native`): it asks the outside a text and gives its answer, so the
model knows that a file, say, was asked for, and leaves out what happens to it. A call through a
function value adds nothing (facts.calls-through-function-values): a function value is no site.

Each capability is a limit, `without console` and the others (`Limits.caps`), which
`Program.CapLimited` checks as E0204: a body that the limit covers holds no site of the
capability. Its promise is `Program.CapsKept` (`Stilt.Capabilities.Theorem`).
-/

namespace Stilt

/-- Whether an operation is a native of the capability `c`: of `console`, a write to the output
or to standard error and a read of the input, and of each, its own native
(facts.capability-natives). -/
def Op.ofCap (c : Cap) : Op → Bool
  | .world (.write _ _) | .world .readLine | .world .readAll => c = .console
  | .world (.native c') => c = c'
  | _ => false

/-- Whether a form is a native of the capability `c`: of `spawn`, `task.spawn` and `s.spawn`
(tasks.implicit-effects-and-capabilities). -/
def Form.ofCap : Cap → Form → Bool
  | .spawn, .spawn | .spawn, .scopeSpawn => true
  | _, _ => false

/-- The sites of the capability `c`, beside the uses of a function that has it: its natives. A
`when` is none. -/
def Site.cap (c : Cap) : Site where
  op := Op.ofCap c
  form := Form.ofCap c
  held := false
  op_substTys s o := by
    cases o
    case world k => cases k <;> rfl
    all_goals rfl

/-- Whether `e` holds no site of the capability `c`, the functions of `L` having it, at any
depth, the bodies of closure literals and of handler literals included (facts.capabilities). -/
abbrev Expr.capFree (e : Expr) (D : Decls) (c : Cap) (L : List Name) : Bool := e.clear (.cap c) D L

/-- The functions that have the capability `c` (facts.capabilities): the fixed point from no
function, each round adding the functions whose bodies hold a site given the last. -/
abbrev Decls.caps (D : Decls) (c : Cap) : List Name := D.having (.cap c)

/-- E0204 for the capabilities (facts.capabilities and facts.without): the body of each function
limited by `without c`, and `main`'s when it is, holds no site of `c`: no native of `c`, no
function that has `c`, named or called, and no closure literal or handler literal whose body
holds one. -/
def Program.CapLimited (p : Program) : Prop :=
  (∀ d ∈ p.decls.fns, ∀ c ∈ d.limits.caps, d.body.capFree p.decls c (p.decls.caps c) = true) ∧
    ∀ c ∈ p.limits.caps, p.main.capFree p.decls c (p.decls.caps c) = true

instance (p : Program) : Decidable p.CapLimited := by
  unfold Program.CapLimited; exact inferInstance

end Stilt
