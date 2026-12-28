import Stilt.Projections.Exits
import Stilt.Staging.CongSim

/-!
# What a release build may do with staged code

The annotations of staging allow a build to run static code while it compiles, and require
nothing of the program that runs (meta.erasure). The model has no annotation, since erasing one
changes nothing: a staged `if`, `for` or `match` is the one without `comptime`. What the rule
lets a release build do is a rewriting of that code, `Fold`:

- an `if` whose condition is static keeps one branch;
- a `for` over a static list becomes one block for each element, where the loop's variable is a
  `let` of that element;
- a `match` on a static value keeps one arm, where the arm's names are `let`s of the value's
  parts.

A build repeats them, since a block that stands for one turn of a loop knows the loop's variable
(`Cong.letKnown`), and so folds what the turns of the loop test in turn.

The model folds only what is the same in every instance of a function: `Fixed` code names no
type parameter. An implementation that compiles each instance apart folds more. A `for` whose
body has a `break` or a `continue` of its own stays a loop, and so does what stands inside a
closure literal.
-/

namespace Stilt.Staging

/-- Code that is the same in every instance of the function that holds it. -/
def Fixed (e : Expr) : Prop := (∀ s, e.substTys s = e) ∧ ∀ s, e.substRows s = e

/-- One block for each turn of a loop. -/
def unroll (x : Name) (τ : Ty) (body : Expr) : List Expr → Expr
  | [] => .unit
  | e :: es => .seq (.letIn x τ e body) (unroll x τ body es)

/-- The names of an arm, each a `let` of its part. -/
def lets : List Name → List (Ty × Expr) → Expr → Expr
  | x :: xs, (τ, e) :: es, body => .letIn x τ e (lets xs es body)
  | _, _, body => body

variable (D D' : Decls) (wb : WriteBack)

/-- Literals that stand for values, wherever they are. -/
inductive Literals (C : Nat) : List Expr → List Value → Prop
  | nil : Literals C [] []
  | cons {e : Expr} {v : Value} {es : List Expr} {vs : List Value} :
      Settles D wb [] e v C → Fixed e → e.writes = [] → Literals C es vs →
      Literals C (e :: es) (v :: vs)

/-- The arm that a value takes, when the arms before it don't match and it has no guard. -/
inductive Takes (v : Value) : List Stilt.Arm → List Name → List Value → Expr → Prop
  | here {q : Pattern} {xs : List Name} {b : Expr} {arms : List Stilt.Arm} {us : List Value} :
      q.matchOn v = some us → xs.length = us.length → Takes v (⟨q, xs, none, b⟩ :: arms) xs us b
  | next {q : Pattern} {ys xs : List Name} {b' b : Expr} {arms : List Stilt.Arm} {us : List Value} :
      q.matchOn v = none → Takes v arms xs us b → Takes v (⟨q, ys, none, b'⟩ :: arms) xs us b

/-- The initializers whose values a build knows, found within `C` steps. -/
def KnownInit (C : Nat) (σ : Known) (e : Expr) (v : Value) : Prop := Settles D wb σ e v C ∧ Fixed e

/-- One folding of staged code of the program that declares `D`, for a build whose declarations
are `D'` (meta.erasure). `C` bounds how deep the evaluation of the static code goes and how long
what it folds is. -/
inductive Fold (C : Nat) (σ : Known) : Expr → Expr → Prop
  | ifTrue {c a b : Expr} {τ : Ty} {x : Name} : Settles D wb σ c (.bool true) C → Fixed c →
      Fold C σ (.if c τ a b) (.letIn x τ a (.var x))
  | ifFalse {c a b : Expr} {τ : Ty} {x : Name} : Settles D wb σ c (.bool false) C → Fixed c →
      Fold C σ (.if c τ a b) (.letIn x τ b (.var x))
  | «for» {x : Name} {τ : Ty} {e b : Expr} {vs : List Value} {es : List Expr} :
      Settles D wb σ e (.list vs) C → Fixed e → Literals D' wb C es vs → es.length ≤ C →
      b.exits false true = true → Fold C σ (.for x τ e b) (unroll x τ b es)
  | «match» {e b : Expr} {τ : Ty} {v : Value} {arms : List Stilt.Arm} {xs : List Name}
      {us : List Value} {es : List (Ty × Expr)} {y : Name} :
      Settles D wb σ e v C → Fixed e → Takes v arms xs us b → Literals D' wb C (es.map Prod.snd) us →
      es.length ≤ C → Fold C σ (.match e τ arms) (.letIn y τ (lets xs es b) (.var y))

end Stilt.Staging
