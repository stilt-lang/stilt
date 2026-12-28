import Stilt.Coverage.Pats

/-!
# The usefulness algorithm

`useful D fuel τs rows q` is Maranget's algorithm (patterns.algorithm): it looks for a vector of
values of the types `τs` that `q` matches and none of `rows` does, and answers `no`, or `yes`
with a witness, a vector of patterns for such values. It is written as both implementations write
it, so that its witnesses are theirs:

* a column of lists is split into each length up to the longest pattern's and the lists longer
  (`listCases`);
* a column whose rows name every constructor of its type that builds values is split into those,
  in the order declared;
* any other column is settled by the rows that begin with `_`, and the witness names the first
  constructor that no row does (`missing`).

It takes one step a column, on `fuel`, and answers `out` when the fuel runs out, which
`Stilt.Coverage.Ends` proves it doesn't with the fuel that `fuelFor` counts.
-/

namespace Stilt.Coverage

/-- What a check answers: it ran out of fuel, it found that nothing is left, or what is. -/
inductive Answer where
  | out
  | no
  | yes (witness : List Pat)

/-- The first answer that isn't `no`. -/
def firstYes {α : Type} (f : α → Answer) : List α → Answer
  | [] => .no
  | a :: as =>
    match f a with
    | .no => firstYes f as
    | r => r

/-- A witness for a constructor's `n` fields and what follows, as one for the values it
builds. -/
def Answer.rebuild (c : Ctor) (n : Nat) : Answer → Answer
  | .yes w => .yes (.ctor c (w.take n) :: w.drop n)
  | r => r

/-- A witness for the other columns, after `p`. -/
def Answer.after (p : Pat) : Answer → Answer
  | .yes w => .yes (p :: w)
  | r => r

/-- The alternatives of a pattern. -/
def Pat.alts : Pat → List Pat
  | .or p q => p.alts ++ q.alts
  | p => [p]

/-- The rows, one for each alternative of their first patterns. -/
def expand (rows : List (List Pat)) : List (List Pat) :=
  rows.flatMap fun
    | p :: rest => p.alts.map (· :: rest)
    | [] => [[]]

/-- The patterns for the `n` fields of the constructor `c`, if a pattern matches values that it
builds. -/
def specHead (c : Ctor) (n : Nat) : Pat → Option (List Pat)
  | .wild => some (wilds n)
  | .ctor c' ps => if c' = c then some ps else none
  | .prefix ps => if ps.length ≤ n then some (ps ++ wilds (n - ps.length)) else none
  | .or _ _ | .other _ => none

/-- The rows that match values built by a constructor, its fields in place of the first
column. -/
def spec (c : Ctor) (n : Nat) (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun
    | p :: rest => (specHead c n p).map (· ++ rest)
    | [] => none

/-- The rows that begin with `_`, without it. -/
def defaults (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun
    | .wild :: rest => some rest
    | _ => none

/-- The constructors that rows begin with. -/
def heads (rows : List (List Pat)) : List Ctor :=
  rows.filterMap fun
    | .ctor c _ :: _ => some c
    | _ => none

/-- One more than the longest list that a pattern matches exactly, or as many as it lists
before a rest. -/
def Pat.reach : Pat → Nat
  | .ctor (.len k) _ => k + 1
  | .prefix ps => ps.length
  | _ => 0

/-- The length from which no pattern tells the lists of a column apart. -/
def longest (rows : List (List Pat)) (q : Pat) : Nat :=
  rows.foldr (fun r m => match r with | p :: _ => max p.reach m | [] => m) q.reach

/-- The lengths that a column of lists is split into. -/
def listCases (n : Nat) : List Ctor := (List.range n).map .len ++ [.atLeast n]

def _root_.Stilt.Ty.isList : Ty → Bool
  | .list _ => true
  | _ => false

/-- The pattern of the values whose constructor no row begins with: `_` when no row begins with
one, a constructor that none does when the type's are listed, or any value but those named. -/
def missing (cs : Option (List (Ctor × List Ty))) (seen : List Ctor) : Pat :=
  if seen.isEmpty then .wild else
  match cs with
  | some cs =>
    match cs.find? fun c => !seen.contains c.1 with
    | some c => .ctor c.1 (wilds c.2.length)
    | none => .wild
  | none => .other seen

/-- Whether `q` matches values of the types `τs` that no row does (patterns.algorithm). -/
def useful (D : Decls) : Nat → List Ty → List (List Pat) → List Pat → Answer
  | 0, _, _, _ => .out
  | n + 1, τs, rows₀, q =>
    let rows := expand rows₀
    if rows.any (·.all Pat.isWild) then .no else
    match τs, q with
    | τ :: τs, p :: rest =>
      let split (c : Ctor) : Answer :=
        let us := fieldsOf D τ c
        match specHead c us.length p with
        | some ps => (useful D n (us ++ τs) (spec c us.length rows) (ps ++ rest)).rebuild c us.length
        | none => .no
      match p with
      | .or a b => firstYes (fun p' => useful D n (τ :: τs) rows (p' :: rest)) (Pat.or a b).alts
      | .other _ => .no
      | p =>
        if τ.isList then firstYes split (listCases (longest rows p)) else
        match p with
        | .ctor c _ => split c
        | .wild =>
          let seen := heads rows
          let cs := ctorsOf D τ
          if cs.any fun cs => cs.all fun c => seen.contains c.1 then
            firstYes (fun c => split c.1) (cs.getD [])
          else (useful D n τs (defaults rows) rest).after (missing cs seen)
        | _ => .no
    | _, _ => .yes []

end Stilt.Coverage
