import Stilt.Analysis.Arms

/-!
# Widening

How the analysis reaches a loop's head facts (facts.widening): by visiting the loop again
until they stop changing, each later set the join of the facts before the loop with those that
a visit of the body gives back, widened pair by pair where it grew, to the least of the loop's
thresholds at least as large, and dropped where none is or from the sixth visit on; then one
more visit, from the closed last set, narrows them. `headFacts` gives the result, which the
analysis keeps only when it checks: the facts before the loop give it, and a turn of the body
gives it back (`whileRes` and the others in `Stilt.Analysis.Analyze`).
-/

namespace Stilt

mutual

/-- The integer literals of a pattern. -/
def Pattern.intLits : Pattern → List Int
  | .int c => [c]
  | .tuple ps | .variant _ _ ps | .list ps _ => patternsIntLits ps
  | .record _ fps => fieldPatternsIntLits fps
  | .or p q => p.intLits ++ q.intLits
  | .const _ p => p.intLits
  | _ => []

def patternsIntLits : List Pattern → List Int
  | [] => []
  | p :: ps => p.intLits ++ patternsIntLits ps

def fieldPatternsIntLits : List (Name × Pattern) → List Int
  | [] => []
  | (_, p) :: fps => p.intLits ++ fieldPatternsIntLits fps

end

mutual

/-- The integer literals of an expression's text, its closures and patterns included. -/
def Expr.intLits : Expr → List Int
  | .int k => [k]
  | .var _ | .move _ | .bool _ | .unit | .break | .continue | .fnRef _ _ _ | .method _ _ _ => []
  | .closure _ _ _ b => b.intLits
  | .held _ hs body => exprsIntLits hs ++ body.intLits
  | .record _ _ fields => fieldsIntLits fields
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => exprsIntLits es
  | .field e _ | .raise e | .try e | .form _ e | .return e | .loop e | .perform _ e => e.intLits
  | .index a b | .seq a b | .while a b | .tryCatch a _ _ b _ | .withH _ _ a b
  | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b => a.intLits ++ b.intLits
  | .call callee args _ => callee.intLits ++ argsIntLits args
  | .assign ⟨_, path⟩ value => pathIntLits path ++ value.intLits
  | .if c _ a b => c.intLits ++ a.intLits ++ b.intLits
  | .match e _ arms => e.intLits ++ armsIntLits arms

def exprsIntLits : List Expr → List Int
  | [] => []
  | e :: es => e.intLits ++ exprsIntLits es

def fieldsIntLits : List (Name × Expr) → List Int
  | [] => []
  | (_, e) :: fields => e.intLits ++ fieldsIntLits fields

def argsIntLits : List Arg → List Int
  | [] => []
  | .value e :: args => e.intLits ++ argsIntLits args
  | .inout ⟨_, path⟩ :: args => pathIntLits path ++ argsIntLits args

def pathIntLits : List Projection → List Int
  | [] => []
  | .field _ :: path => pathIntLits path
  | .index i :: path => i.intLits ++ pathIntLits path

def armsIntLits : List Arm → List Int
  | [] => []
  | ⟨p, _, guard, body⟩ :: arms =>
    p.intLits ++ guardIntLits guard ++ body.intLits ++ armsIntLits arms

def guardIntLits : Option Expr → List Int
  | none => []
  | some g => g.intLits

end

/-- The facts of `C` that `S` gives, all of them where `S` is contradictory. -/
def Facts.keptBy (C S : Facts) : Facts :=
  if S.contra then C else
    { diffs := C.diffs.filter fun d => S.entails ⟨[d], []⟩,
      nonzero := C.nonzero.filter fun t => S.entails ⟨[], [t]⟩ }

/-- A loop's candidate head facts: from `C`, the facts that a turn of the loop doesn't keep
dropped, `k` times over, where `turn` gives the facts at the end of a turn from those at its
head. -/
def loopHead (turn : Facts → Facts) : Nat → Facts → Facts
  | 0, C => C
  | k + 1, C => loopHead turn k (C.keptBy (turn C).close)

/-- The eight integer types. -/
def IntTy.all : List IntTy := [.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64]

/-- A loop's thresholds (facts.widening): the integer literals of its text, their negations,
each of those plus one and minus one, the least and greatest values of each integer type, 0 and
2^48. -/
def thresholds (e : Expr) : List Int :=
  let ls := e.intLits ++ e.intLits.map (- ·)
  ls ++ ls.map (· + 1) ++ ls.map (· - 1) ++ IntTy.all.flatMap (fun k => [k.min, k.max]) ++
    [0, 2 ^ 48]

/-- The least threshold at least `c`. -/
def widenTo (T : List Int) (c : Int) : Option Int := (T.filter (c ≤ ·)).min?

/-- A later visit's set (facts.widening): pair by pair, the last set's `c` where the join `J`
of the facts before the loop with those the visit gives back has no greater one, and where it
grew, the least threshold at least as large, or no fact when none is or when `late`, from the
sixth visit on; the terms non-zero in both. -/
def Facts.widen (T : List Int) (late : Bool) (S J : Facts) : Facts :=
  { diffs := S.diffs.filterMap fun d => (J.bound d.t d.u).bind fun c =>
      if c ≤ d.c then some d else if late then none else (widenTo T c).map fun c' => ⟨d.t, d.u, c'⟩,
    nonzero := S.nonzero.filter (· ∈ J.nonzero) }

/-- Visits of a loop from the set `S` of the `k`th, where `turn` gives the facts at the end of
a turn and at each `continue` from those at its head and `F` holds before the loop, until a set
equals the last, with at most `fuel` more. -/
def widenVisits (T : List Int) (F : Facts) (turn : Facts → Facts) : Nat → Nat → Facts → Facts
  | 0, _, S => S
  | fuel + 1, k, S =>
    let S' := S.widen T (decide (6 ≤ k + 1)) (F.join (turn S.close))
    if S' = S then S else widenVisits T F turn fuel (k + 1) S'

/-- A loop's head facts (facts.widening): the visits from the facts `F` before it, then one more
from the closed last set, joined with `F` and closed. -/
def headFacts (T : List Int) (F : Facts) (turn : Facts → Facts) : Facts :=
  let S := widenVisits T F turn (8 + F.diffs.length + F.nonzero.length) 1 F
  (F.join (turn S.close)).close

/-- Of the candidates, the first that `check` accepts, or `J` when none does. -/
def pickHead (check : Facts → Bool) : List Facts → Facts → Facts
  | [], J => J
  | I :: Is, J => if check I then I else pickHead check Is J

/-- A loop's head facts (facts.loop-heads, facts.widening): those that widening reaches from the
facts `F` before it (`headFacts`, with the thresholds `T`), when `check` accepts them, and
otherwise those found by dropping, three times over, each fact of `F` that a turn doesn't give
back (`loopHead`). A term is a binding's current value, so these facts are on the bindings in
scope at the head, each binding the loop assigns standing for its value at each visit of the
head, as its head term does, and on the values read and not yet used around the loop; `turn`
gives the facts at the end of a turn and at each `continue` once the bindings the body declares
end, the facts on them gone. The analysis keeps either set only when it checks. -/
def headOf (T : List Int) (F : Facts) (check : Facts → Bool) (turn : Facts → Facts) : Facts :=
  pickHead check [headFacts T F turn] (loopHead turn 3 F)

end Stilt
