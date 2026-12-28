import Stilt.Panics.Overflow
import Stilt.Panics.Signs
import Stilt.Places

/-!
# Code without panics

Whether code holds no operation that adds the implicit effect `panic`
(effects.panicking-operations): no index, whether of a place or of a value
(std.lists) but one that tests or a range loop prove in bounds, no operation that `Op.panicFree` leaves out, but `/`, `%`,
`div_euclid` and `rem_euclid` by a divisor that is proved not zero, and no
closure literal whose body holds one (facts.inference), a handler's bodies
among them; a performance and a `with` add nothing of their own
(handlers.implicit-effects-and-capabilities). A divisor is proved when
it is written as an integer literal other than zero, when it is the variable of
a `for` over a range from a positive literal, which is known positive
(facts.known-signs), or when it is a variable `d` that a test guards, with nothing between them writing `d` (facts.divisors):
`G` holds the variables that the tests around the code guard, the code after
an `if` whose then-branch always jumps counting on the negation of its test, and code drops
each of them that it writes, or that a binding hides, before the code after it. A `let` or a
`var` whose initial value is known non-negative gives its name that fact (`Expr.bindFacts`,
facts.known-signs), which code drops once it writes the binding too.
Naming a function, to call it or as a value, adds `panic` unless it is one of the
functions `lim` covers, which are without `panic` wherever they are named
(effects.without-panic): `Decls.PanicCover` says that they are, and a program is
panic-free when every function it declares is covered (`Program.PanicFree`). Where `lim`
rules out `overflow` too, no operation that can overflow at its types is allowed
(`Op.overflowFreeOn`), and no index computed by arithmetic (effects.without-overflow). Where
`lim` allows panics, as `without overflow` alone does, an operation that panics, an index of
a value and a store at an index of a place are allowed, with their indexes checked as code.
-/

namespace Stilt

/-- `/`, `%` and the integer methods, which a divisor written as a literal other
than zero keeps from panicking (effects.panicking-operations). -/
def Op.byDivisor : Op → Bool
  | .arith _ _ | .intMethod _ _ => true
  | _ => false

/-- Whether an expression is a variable, which reads its value with no arithmetic. -/
def Expr.isVar : Expr → Bool
  | .var _ => true
  | _ => false

/-- Whether the operands of an operation end in a divisor written as an integer
literal other than zero, `n / 2`'s. -/
def literalDivisor (es : List Expr) : Bool := (literalOperand es).any (· != 0)

/-- Whether the operands of an operation end in a divisor that a test guards: a
variable of `G` that the operand before it doesn't write. -/
def guardedDivisor (G : List Known) : List Expr → Bool
  | [a, b] => match b.readVar? with
    | some d => decide (Known.nonzero d ∈ G) && decide (d ∉ a.writes)
    | none => false
  | _ => false

/-- Whether the facts `G` give `0 <= j + k` and `j + k < xs.len()`: from `j >= 0`
and `k >= 0`, or `j >= a` with `a + k >= 0`; and from `j < xs.len()` and `k <= 0`, or
`j + c < xs.len()` with `k <= c`. -/
def Known.bounds (G : List Known) (j xs : Name) (k : Int) : Bool :=
  (decide (0 ≤ k) && decide (Known.nonneg j ∈ G) ||
      G.any fun f => match f with
        | .atLeast y a => y == j && decide (0 ≤ a + k)
        | _ => false) &&
    (decide (k ≤ 0) && decide (Known.below j xs ∈ G) ||
      G.any fun f => match f with
        | .belowBy y ys c => y == j && ys == xs && decide (k ≤ c)
        | _ => false)

/-- Whether `xs[i]` reads a list within its bounds: `xs` is a variable and `i` is a
variable `j`, `j + k` or `j - k` with `k` a literal, and the facts around it give
`0 <= i` and `i < xs.len()`: tests, as `j >= 0 && j < xs.len()` gives them
(facts.guards), or a range loop (facts.range-loops). A literal index, `xs[0]`, is left out,
and so is the test `!xs.is_empty()`. -/
def guardedIndex (G : List Known) (e i : Expr) : Bool :=
  match e.readVar?, i.offset? with
  | some xs, some (j, k) => Known.bounds G j xs k
  | _, _ => false

/-- Whether `xs[c]` reads a list within its bounds for an integer literal `c`: `xs` is a variable,
`c` isn't negative, and the facts around it give `c' < xs.len()` for a literal `c'` no less than
`c`, as the tests `c' < xs.len()`, `xs.len() > c'`, `!xs.is_empty()` and `xs.len() >= 1` do, the
last two `0 < xs.len()` (facts.guards). -/
def literalIndex (G : List Known) (e i : Expr) : Bool :=
  match e.readVar?, i.intLit? with
  | some xs, some c => decide (0 ≤ c) && G.any fun f => match f with
    | .longer ys k => ys == xs && decide (c ≤ k)
    | _ => false
  | _, _ => false

/-- Whether `m[k]` reads a key the map has: `m` is a variable, `k` a variable or a
literal, and the tests around it give `m.contains(k)` (facts.keys). -/
def guardedKey (G : List Known) : List Expr → Bool
  | [a, k] => match a.readVar?, k.keyTerm? with
    | some m, some kt => decide (Known.has m kt ∈ G)
    | _, _ => false
  | _ => false

/-- Whether a range's start is a literal or a variable, which reads no more than
the frame. -/
def Expr.isLow : Expr → Bool
  | .int _ | .var _ => true
  | _ => false

/-- The facts that the start of a range gives the loop's variable `x`: from a literal
`a`, that it isn't zero, from a positive start, isn't negative, from one that isn't,
and is no less than `a`; from a variable that the facts `G` before the loop know not
negative, that it isn't negative either (facts.known-signs). A literal constant is its
literal in the calculus. A start known non-negative by `len()`, `+` or `*`, which
facts.known-signs gives too, gives nothing here, unless a binding holds it first
(`Expr.bindFacts`). -/
def Expr.lowFacts (G : List Known) (x : Name) : Expr → List Known
  | .int a => (if 0 < a then [.nonzero x] else []) ++ (if 0 ≤ a then [.nonneg x] else []) ++ [.atLeast x a]
  | .var a => if Known.nonneg a ∈ G then [.nonneg x] else []
  | _ => []

/-- The facts that a `for` over a range from a literal or a variable gives its
variable `x` in its body: its start's, and, up to `xs.len() - c`, that it is below
the list's length by more than `c`, when the body doesn't resize `xs`, storing it
whole or passing it `inout` whole, and `x` isn't `xs` (facts.range-loops). -/
def Expr.rangeFacts (G : List Known) : Expr → Name → Expr → List Known
  | .op (.list (.range inclusive)) [lo, hi], x, body =>
    if lo.isLow then
      lo.lowFacts G x ++
        match inclusive, hi.lenLess? with
        | false, some (xs, c) => if xs ≠ x ∧ xs ∉ body.resizes then [.belowBy x xs c] else []
        | _, _ => []
    else []
  | _, _, _ => []

/-- Whether `xs[e] = value` stores within the list's bounds: the place is one index
below its root, `e` is proved an index of the root's list as `guardedIndex` proves
one, and `value`, which runs after `e`, doesn't resize the list (facts.guards and
facts.range-loops). A store through an index and then fields, `xs[i].f = v`, is left out. -/
def guardedStore (G : List Known) (p : Place) (value : Expr) : Bool :=
  match p.path with
  | [.index e] => match e.offset? with
    | some (j, k) => Known.bounds G j p.root k && decide (p.root ∉ value.resizes)
    | none => false
  | _ => false

/-- Whether a step of a place is a field, or an index that a variable gives, which reads
its value with no arithmetic. -/
def Projection.byVar : Projection → Bool
  | .field _ => true
  | .index i => i.isVar

/-- Whether an operation on the operands `es` can't panic, but with `overflow`: one that
`Op.panicFree` keeps, `m[k]` of a key that the facts `G` know the map has (facts.keys), and
`/`, `%` and an integer method by a divisor proved not zero (facts.divisors): an integer
literal other than zero, which a literal constant is in the calculus (`literalDivisor`), or a
variable that `G` knows not zero, which a test that gives `d != 0`, `d > 0` or `d < 0`, or
the mirror of one, gives, as the negation of `d == 0` does, and which the variable of a `for`
over a range from a positive literal, known positive, is (`guardedDivisor`), with nothing
between them writing it. -/
def Op.panicFreeOn (G : List Known) (o : Op) (es : List Expr) : Bool :=
  o.panicFree || (o.byDivisor && (literalDivisor es || guardedDivisor G es)) ||
    (o == .map .index && guardedKey G es)

section

variable (lim : Limited)

mutual

/-- Whether `e`, where the tests around it guard the variables of `G`, holds no
operation that adds `panic`, its closure literals' bodies included. A
performance adds none of its own, as a call through a stored function value
doesn't, and neither does a `with`: a handler's bodies are closure literals of
the code that writes them (handlers.implicit-effects-and-capabilities). A `when` adds
only `deadlock`, which `without panic` doesn't rule out
(shared.when-on-value-already-held); its names carry no fact. Naming a function, to call
it or as a value, adds `panic` unless `lim` covers it: a function limited by
`without panic` counts as one that can't panic wherever it is named
(effects.without-panic). A call through a function value adds nothing: a closure
literal's body is checked where it is written, a named function where it is named
(facts.calls-through-function-values). Where `lim` rules out `overflow`, an operation that
can overflow at its types is a site too (`Op.overflowFreeOn`), and so is an index that
arithmetic computes (effects.without-overflow). Its tests are four of the rules of acceptance
(facts.rules-of-acceptance), the range loop, the guard, the divisor and the key, each a shape
of the body's text and of the names it binds, read with no fact of an analysis; the counting
loop and shrinking recursion are `Program.DivLimited`'s. -/
def Expr.panicFreeIn : List Known → Expr → Bool
  | _, .var _ | _, .move _ | _, .int _ | _, .bool _ | _, .unit | _, .break | _, .continue => true
  | _, .fnRef f _ _ => lim.fn f
  | _, .method t m _ => lim.method t m
  | G, .record _ _ fields => fieldsPanicFree G fields
  | G, .variant _ _ _ es => exprsPanicFree G es
  | G, .list _ es => exprsPanicFree G es
  | G, .op o es =>
    (lim.panics || o.panicFreeOn G es) && (lim.overflows || o.overflowFreeOn es) && exprsPanicFree G es
  | G, .view es => (lim.panics || es.length == 1) && exprsPanicFree G es
  | G, .field e _ => e.panicFreeIn G
  | G, .index e i => guardedIndex G e i && (lim.overflows || i.isVar) || literalIndex G e i ||
    lim.panics && e.panicFreeIn G && i.panicFreeIn (withoutNames G e.writes)
  | _, .closure _ _ _ body => body.panicFreeIn []
  | G, .call callee args _ =>
    callee.panicFreeIn G && argsPanicFree (withoutNames G callee.writes) args
  | G, .letIn x _ init body =>
    init.panicFreeIn G &&
      body.panicFreeIn (withoutNames (withoutNames G init.writes) [x] ++ init.bindFacts G x)
  | G, .varIn x _ init body =>
    init.panicFreeIn G &&
      body.panicFreeIn (withoutNames (withoutNames G init.writes) [x] ++ init.bindFacts G x)
  | G, .assign ⟨x, ps⟩ value =>
    (Place.indexFree ⟨x, ps⟩ || guardedStore G ⟨x, ps⟩ value && (lim.overflows || ps.all Projection.byVar)) &&
      value.panicFreeIn G ||
    lim.panics && pathPanicFree G ps && value.panicFreeIn (withoutNames G (pathWrites ps))
  | G, .seq a b => a.panicFreeIn G && b.panicFreeIn (withoutWrites G a.writes a.resizes ++ a.after)
  | G, .if c _ a b =>
    c.panicFreeIn G && a.panicFreeIn (withoutNames G c.writes ++ c.facts) &&
      b.panicFreeIn (withoutNames G c.writes ++ c.negFacts)
  | G, .match e _ arms => e.panicFreeIn G && armsPanicFree (withoutNames G e.writes) arms
  | G, .for x _ e body =>
    e.panicFreeIn G &&
      body.panicFreeIn (withoutNames (withoutNames (withoutNames G e.writes) body.writes) [x] ++
        e.rangeFacts G x body)
  | G, .raise e => e.panicFreeIn G
  | G, .try e | G, .form _ e => e.panicFreeIn G
  | G, .tryCatch e _ x handler _ =>
    e.panicFreeIn G && handler.panicFreeIn (withoutNames (withoutNames G e.writes) [x])
  | _, .while c body => c.panicFreeIn [] && body.panicFreeIn c.facts
  | _, .loop body => body.panicFreeIn []
  | G, .return e => e.panicFreeIn G
  | G, .perform _ e => e.panicFreeIn G
  | G, .withH _ _ h b => h.panicFreeIn G && b.panicFreeIn (withoutNames G h.writes)
  | G, .held ns hs body =>
    exprsPanicFree G hs && body.panicFreeIn (withoutNames (withoutNames G (exprsWrites hs)) (ns.map Prod.fst))

/-- Whether no expression of a list adds `panic`, each guarded by what the ones
before it don't write. -/
def exprsPanicFree : List Known → List Expr → Bool
  | _, [] => true
  | G, e :: es => e.panicFreeIn G && exprsPanicFree (withoutNames G e.writes) es

/-- Whether no field of a record literal adds `panic`. -/
def fieldsPanicFree : List Known → List (Name × Expr) → Bool
  | _, [] => true
  | G, (_, e) :: fields => e.panicFreeIn G && fieldsPanicFree (withoutNames G e.writes) fields

/-- Whether the indexes of a place's path add no `panic`, where `lim` allows the index
itself to panic, each guarded by what the ones before it don't write. -/
def pathPanicFree : List Known → List Projection → Bool
  | _, [] => true
  | G, .field _ :: ps => pathPanicFree G ps
  | G, .index i :: ps => i.panicFreeIn G && pathPanicFree (withoutNames G i.writes) ps

/-- Whether no argument of a call adds `panic`: an `inout` argument's place holds
no index. -/
def argsPanicFree : List Known → List Arg → Bool
  | _, [] => true
  | G, .value e :: args => e.panicFreeIn G && argsPanicFree (withoutNames G e.writes) args
  | G, .inout p :: args => p.indexFree && argsPanicFree G args

/-- Whether no arm of a `match` adds `panic`, an arm's binders hiding the facts
about their names. -/
def armsPanicFree : List Known → List Arm → Bool
  | _, [] => true
  | G, ⟨_, binders, guard, body⟩ :: arms =>
    guardPanicFree (withoutNames (withoutNames G (guardWrites guard)) binders) guard &&
      body.panicFreeIn (withoutNames (withoutNames G (guardWrites guard)) binders) &&
      armsPanicFree (withoutNames G (guardWrites guard)) arms

/-- Whether an arm's guard adds no `panic`. A guard may run once for each way its pattern
matches, and the arm's body and the next arms run after it, so none of them knows what it
writes. -/
def guardPanicFree : List Known → Option Expr → Bool
  | _, none => true
  | G, some g => g.panicFreeIn G

end

/-- Whether `e` holds no operation that adds `panic`, with no test around it. -/
def Expr.panicFree (e : Expr) : Bool := e.panicFreeIn lim []

end

/-- The functions that `lim` covers hold no operation that adds `panic`, and name only
functions it covers, and each impl's method `m` of a trait `t` is covered when `t.m` is:
code under `without panic` can count on every function it names
(effects.without-panic). -/
structure Decls.PanicCover (D : Decls) (lim : Limited) : Prop where
  fns : ∀ d ∈ D.fns, lim.fn d.name = true → d.body.panicFree lim = true
  methods : ∀ t m h i, lim.method t m = true → D.traitImpl? t h = some i →
    lim.fn (implName t h m) = true

/-- Every body a program declares, and `main`, holds no operation that adds
`panic`: the whole program is limited by `without panic` (effects.without-panic). -/
def Program.PanicFree (p : Program) : Prop :=
  (∀ d ∈ p.decls.fns, d.body.panicFree Limited.all = true) ∧ p.main.panicFree Limited.all = true

theorem Program.PanicFree.cover {p : Program} (hp : p.PanicFree) : p.decls.PanicCover Limited.all :=
  ⟨fun d hd _ => hp.1 d hd, fun _ _ _ _ _ _ => rfl⟩

end Stilt
