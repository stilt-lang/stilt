import Stilt.Analysis.Ops

/-!
# The arms of a `match`

What the analysis gives the arms of a `match` (facts.match-arms): each arm starts with the
facts after its scrutinee, whose value stands for `res`, an integer literal pattern adding that
the value is the literal's, and an or-pattern of literals the join of what each adds; the names
its pattern binds take no fact of their own, and their facts are dropped where the arm ends. The
facts after the `match` are those that every arm keeps (facts.joins).
-/

namespace Stilt

/-- The facts closed once added, and in a large body only their bounds kept (facts.large-bodies). -/
def Facts.tidy (L : Bool) (F : Facts) : Facts := if L then F.close.onlyBounds else F.close

/-- The facts that every outcome of a scope keeps once its binding of `x` ends. -/
def Facts.unbind (F : Facts) (x : Name) : Facts := F.restrict fun t => decide (x ∉ t.reads)

/-- Whether a term reads none of the names `xs`. -/
def Term.free (xs : List Name) (t : Term) : Bool := decide (∀ y ∈ t.reads, y ∉ xs)

/-- The facts on the terms that read none of the names `xs`. -/
def Facts.freeOf (F : Facts) (xs : List Name) : Facts := F.restrict (Term.free xs)

/-- The facts of every outcome of code once the bindings of `xs` end, the last of them first. -/
def Facts.unbindAll (F : Facts) : List Name → Facts
  | [] => F
  | x :: xs => (F.unbindAll xs).unbind x

/-- What an expression gives, once the binding of `x` ends. -/
def Res.unbindR (x : Name) (R : Res) : Res :=
  { post := R.post.unbind x, tt := R.tt.unbind x, ff := R.ff.unbind x, brk := R.brk.unbind x,
    cont := R.cont.unbind x, ok := R.ok }

/-- What an expression gives, once the bindings of `xs` end, the last of them first. -/
def Res.unbindAll (R : Res) : List Name → Res
  | [] => R
  | x :: xs => (R.unbindAll xs).unbindR x

/-- What either of two paths gives, joined where they meet (facts.joins). -/
def Res.joinR (a b : Res) : Res :=
  { post := a.post.join b.post, tt := a.tt.join b.tt, ff := a.ff.join b.ff,
    brk := a.brk.join b.brk, cont := a.cont.join b.cont, ok := a.ok && b.ok }

/-- No outcome: a `match` whose every arm fails, which gets stuck. -/
def Res.never : Res := { post := .bot, tt := .bot, ff := .bot, brk := .bot, cont := .bot, ok := true }

/-- What a pattern that matched the scrutinee's value, `res`, adds to the facts `C`
(facts.match-arms): an integer literal `c`, that the value is `c`, and an or-pattern the join of
what each alternative adds. Every other pattern adds nothing. -/
def patFacts (L : Bool) (C : Facts) : Pattern → Facts
  | .int c => (C.equate .zero c).tidy L
  | .or p q => (patFacts L C p).join (patFacts L C q)
  | _ => C

/-- The facts an arm without a guard starts with, from the facts `C` after the scrutinee, its
pattern `p` binding the names `bs`: what the pattern adds when the scrutinee's value is a linear
form (`lin`), with no fact on the names it binds. -/
def armStart (L lin : Bool) (C : Facts) (p : Pattern) (bs : List Name) : Facts :=
  ((if lin then patFacts L C p else C).noRes).freeOf bs

end Stilt
