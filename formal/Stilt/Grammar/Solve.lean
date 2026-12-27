import Lean.Elab.SyntheticMVars
import Lean.Meta.Eval
import Stilt.Grammar.Check
import Stilt.Grammar.Productions

/-!
# The sets of the grammar's check

The first tokens of each name, the tokens that can follow it and its rank are the
least solutions of equations over the productions. Lean solves them once, when it
reads this module, and `literal%` writes the solution into it as one number. Nothing
rests on how they are found: the check of `Stilt.Grammar.Checked` compares them with
the productions.
-/

namespace Stilt.Grammar

/-- The number of a name. -/
def Name.index : Name → Nat
  | expr l h => 50 + 2 * l.ctorIdx + h.toNat
  | unary h => 70 + h.toNat
  | «postfix» h => 72 + h.toNat
  | catchArm h => 74 + h.toNat
  | n => n.ctorIdx

/-- How many bits a row of a table takes. -/
abbrev rowBits : Nat := 256

/-- A row of a table of sets that is written as one number. -/
def row (table i : Nat) : Nat := (table >>> (rowBits * i)) % 2 ^ rowBits

namespace Solve

/-- The table with these rows. -/
def pack (rows : Array Nat) : Nat := rows.foldr (fun r n => n <<< rowBits ||| r) 0

/-- Goes on with `f` until nothing changes, `fuel` times at most. -/
def iterate (f : Array Nat → Array Nat) : (fuel : Nat) → Array Nat → Array Nat
  | 0, a => a
  | fuel + 1, a => let b := f a; if a = b then a else iterate f fuel b

/-- Applies a function of a name and its row to every row. -/
def update (f : Name → Nat → Nat) (a : Array Nat) : Array Nat :=
  Name.all.foldl (fun a n => a.modify n.index (f n)) a

def begins (first : Array Nat) : Sym Term Name → Nat
  | .term t => setOf t.classes
  | .node n => first[n.index]!

def zeros : Array Nat := .replicate 80 0

/-- The symbols that begin each name. -/
def starts : Array (List (Sym Term Name)) :=
  Name.all.foldl (fun a n => a.set! n.index (Point.heads [production n])) (.replicate 80 [])

/-- The first tokens of each name. -/
def firsts : Array Nat :=
  iterate (update fun n r => starts[n.index]!.foldl (fun r s => r ||| begins zeros s) r) 1 zeros
    |> iterate (fun a => update (fun n r => starts[n.index]!.foldl (fun r s => r ||| begins a s) r) a) 80

/-- The rank of each name: one more than those of the names that begin it. -/
def ranks : Array Nat :=
  iterate (fun a => update (fun n r => starts[n.index]!.foldl (fun r s => match s with
    | .node m => max r (a[m.index]! + 1)
    | .term _ => r) r) a) 80 zeros

/-- For each name inside a production: what can come next in it, and whether it can end it. -/
def places : List (Name × Name × List (Sym Term Name) × Bool) :=
  Name.all.flatMap fun m =>
    let g : Grammar Term Name := { rhs := production, mask := fun _ => 0, special := Term.special, first := fun _ => 0 }
    ((g.points 100000 m).getD []).flatMap fun p =>
      p.heads.filterMap fun s => match s with
        | .node n => let q := p.next s; some (m, n, q.heads, q.nullable)
        | .term _ => none

/-- The tokens that can follow each name. -/
def follows : Array Nat :=
  let first := firsts
  let ps := places.map fun (m, n, hs, last) =>
    (m, n, hs.foldl (fun r s => r ||| begins first s) 0, last)
  iterate (fun a => ps.foldl (fun a (m, n, next, last) =>
    a.modify n.index (· ||| next ||| if last then a[m.index]! else 0)) a) 80 zeros

unsafe def evalNatUnsafe (e : Lean.Expr) : Lean.MetaM Nat :=
  Lean.Meta.evalExpr Nat (Lean.mkConst ``Nat) e

@[implemented_by evalNatUnsafe]
opaque evalNat (e : Lean.Expr) : Lean.MetaM Nat

/-- `literal% e` is the number that `e` evaluates to, written out. -/
elab "literal% " e:term : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (some (Lean.mkConst ``Nat))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  return Lean.mkRawNatLit (← evalNat (← Lean.instantiateMVars e))

end Solve

/-- The tables of the first tokens, of the tokens that follow, and of the ranks. -/
def firstTable : Nat := literal% Solve.pack Solve.firsts
def followTable : Nat := literal% Solve.pack Solve.follows
def rankTable : Nat := literal% Solve.pack Solve.ranks

/-- The classes of a terminal, as a set, by its number. -/
def maskTable : Nat := literal% Solve.pack
  (allTerms.foldl (fun a t => a.set! t.index (setOf t.classes)) (.replicate 170 0))

/-- The grammar of the Reference. -/
def grammar : Grammar Term Name where
  rhs := production
  mask t := row maskTable t.index
  special := Term.special
  first n := row firstTable n.index

end Stilt.Grammar
