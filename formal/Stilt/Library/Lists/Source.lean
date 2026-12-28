import Stilt.Library.Loops
import Stilt.Library.Maps.Natives

/-!
# The functions of `List` that `std/prelude.lt` writes in Stilt

Each definition is the body of its function in `std/prelude.lt`, a `for` loop for a `for` loop.
A function whose source is a `loop` or a `while` is a recursive function of the variables that
its turns change. A function that changes its receiver gives the list it leaves.
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] {T U A K E : Type}

/-! ## With a callback -/

def map (xs : List T) (f : T → m U) : m (List U) := do
  let mut out := []
  for x in xs do
    out := push out (← f x)
  return out

def filter (xs : List T) (keep : T → m Bool) : m (List T) := do
  let mut out := []
  for x in xs do
    if ← keep x then out := push out x
  return out

def filterMap (xs : List T) (f : T → m (Option U)) : m (List U) := do
  let mut out := []
  for x in xs do
    let some y ← f x | continue
    out := push out y
  return out

def fold (xs : List T) (init : A) (f : A → T → m A) : m A := do
  let mut acc := init
  for x in xs do
    acc ← f acc x
  return acc

def any (xs : List T) (p : T → m Bool) : m Bool := do
  for x in xs do
    if ← p x then return true
  return false

def all (xs : List T) (p : T → m Bool) : m Bool := do
  for x in xs do
    if !(← p x) then return false
  return true

def find (xs : List T) (p : T → m Bool) : m (Option T) := do
  for x in xs do
    if ← p x then return some x
  return none

def findIndex (xs : List T) (p : T → m Bool) : m (Option Int) := do
  let mut i := 0
  for x in xs do
    if ← p x then return some i
    i := i + 1
  return none

def count (xs : List T) (p : T → m Bool) : m Int := do
  let mut n := 0
  for x in xs do
    if ← p x then n := n + 1
  return n

def flatMap (xs : List T) (f : T → m (List U)) : m (List U) := do
  let mut out := []
  for x in xs do
    for y in ← f x do
      out := push out y
  return out

def scan (xs : List T) (init : A) (f : A → T → m A) : m (List A) := do
  let mut acc := init
  let mut out := [init]
  for x in xs do
    acc ← f acc x
    out := push out acc
  return out

def reduce (xs : List T) (f : T → T → m T) : m (Option T) := do
  let mut acc : Option T := none
  for x in xs do
    acc ← match acc with
      | some a => some <$> f a x
      | none => pure (some x)
  return acc

def partition (xs : List T) (p : T → m Bool) : m (List T × List T) := do
  let mut yes := []
  let mut no := []
  for x in xs do
    if ← p x then yes := push yes x else no := push no x
  return (yes, no)

def groupBy [BEq K] (xs : List T) (key : T → m K) : m (Map K (List T)) := do
  let mut groups : Map K (List T) := Maps.new
  let mut order := []
  for x in xs do
    let k ← key x
    if !Maps.contains groups k then order := push order k
    let (group, rest) := Maps.remove groups k
    groups := Maps.insert rest k (push (group.getD []) x)
  let mut out := Maps.new
  for k in order do
    out := Maps.insert out k ((Maps.get groups k).getD [])
  return out

def countBy [BEq K] (xs : List T) (key : T → m K) : m (Map K Int) := do
  let mut counts : Map K Int := Maps.new
  for x in xs do
    let k ← key x
    counts := Maps.insert counts k ((Maps.get counts k).getD 0 + 1)
  return counts

def takeWhile (xs : List T) (p : T → m Bool) : m (List T) := do
  let mut out := []
  for x in xs do
    if !(← p x) then break
    out := push out x
  return out

def skipWhile (xs : List T) (p : T → m Bool) : m (List T) := do
  let mut out := []
  let mut skipping := true
  for x in xs do
    if ← (if skipping then p x else pure false) then continue
    skipping := false
    out := push out x
  return out

def minBy [Ord K] (xs : List T) (key : T → m K) : m (Option T) := do
  let mut best : Option (K × T) := none
  for x in xs do
    let k ← key x
    best := match best with
      | some (b, y) => if (compare b k).isLE then some (b, y) else some (k, x)
      | none => some (k, x)
  return best.map Prod.snd

def maxBy [Ord K] (xs : List T) (key : T → m K) : m (Option T) := do
  let mut best : Option (K × T) := none
  for x in xs do
    let k ← key x
    best := match best with
      | some (b, y) => if (compare b k).isGE then some (b, y) else some (k, x)
      | none => some (k, x)
  return best.map Prod.snd

/-- `List.generate(n, f)`. -/
def generate (n : Int) (f : Int → m T) : m (List T) := do
  let mut out := []
  for i in List.range n.toNat do
    out := push out (← f i)
  return out

/-- `xs.retain(keep)`, which reads and writes the list that `m` holds. -/
def retain [MonadStateOf (List T) m] (keep : T → m Bool) : m Unit := do
  let mut kept := []
  for x in ← getThe (List T) do
    if ← keep x then kept := push kept x
  set (σ := List T) kept

/-! ## Without one -/

def first (xs : List T) : Option T := get xs 0

def last (xs : List T) : Option T := get xs (len xs - 1)

/-- The `loop` of `reversed`. -/
def reversedLoop (rest out : List T) : List T :=
  match _h : pop rest with
  | none => out
  | some (x, rest') => reversedLoop rest' (push out x)
termination_by rest.length
decreasing_by rw [pop_eq_some.1 _h, push, List.length_append]; exact Nat.lt_add_one _

def reversed (xs : List T) : List T := reversedLoop xs []

def concat (xs other : List T) : List T := Id.run do
  let mut out := xs
  for x in other do
    out := push out x
  return out

def zip (xs : List T) (other : List U) : List (T × U) := Id.run do
  let mut out := []
  for x in xs do
    let some y := get other (len out) | return out
    out := push out (x, y)
  return out

def enumerate (xs : List T) (start : Int) : Except Panic (List (Int × T)) := do
  let mut out := []
  for x in xs do
    out := push out (← IntTy.i64.checked (start + len out), x)
  return out

def skip (xs : List T) (n : Int) : List T := Id.run do
  let mut out := []
  let mut seen : Int := 0
  for x in xs do
    if seen ≥ n then out := push out x
    seen := seen + 1
  return out

def take (xs : List T) (n : Int) : List T := Id.run do
  let mut out := []
  for x in xs do
    if len out ≥ n then break
    out := push out x
  return out

/-- `List.repeat(x, n)`. -/
def «repeat» (x : T) (n : Int) : List T := Id.run do
  let mut out := []
  for _ in List.range n.toNat do
    out := push out x
  return out

def flatten (lists : List (List T)) : List T := Id.run do
  let mut out := []
  for list in lists do
    for x in list do
      out := push out x
  return out

def unzip (pairs : List (T × U)) : List T × List U := Id.run do
  let mut firsts := []
  let mut seconds := []
  for (x, y) in pairs do
    firsts := push firsts x
    seconds := push seconds y
  return (firsts, seconds)

def chunks (xs : List T) (n : Int) : Except Panic (List (List T)) := do
  if n < 1 then throw (.explicit s!"chunks needs a size of at least 1, not {n}")
  let mut out := []
  let mut chunk := []
  for x in xs do
    chunk := push chunk x
    if len chunk = n then
      out := push out chunk
      chunk := []
  if !chunk.isEmpty then out := push out chunk
  return out

def windows (xs : List T) (n : Int) : Except Panic (List (List T)) := do
  if n < 1 then throw (.explicit s!"windows needs a size of at least 1, not {n}")
  let mut out := []
  let mut window := []
  for x in xs do
    window := push window x
    if len window > n then window := skip window 1
    if len window = n then out := push out window
  return out

/-- `n.clamp(lo, hi)`, `n.max(lo).min(hi)`. -/
def clamp (n lo hi : Int) : Int := min (max n lo) hi

def splitAt (xs : List T) (i : Int) : List T × List T := (take xs i, skip xs i)

def takeLast (xs : List T) (n : Int) : List T := skip xs (len xs - clamp n 0 (len xs))

def skipLast (xs : List T) (n : Int) : List T := take xs (len xs - clamp n 0 (len xs))

/-- `xs.swap(i, j)`. -/
def swap (xs : List T) (i j : Int) : Except Panic (List T) := do
  let mut self := xs
  let x ← index self i
  self ← store self i (← index self j)
  self ← store self j x
  return self

/-- `xs.extend(other)`. -/
def extend (xs other : List T) : List T := Id.run do
  let mut self := xs
  for x in other do
    self := push self x
  return self

/-- `xs.truncate(n)`. -/
def truncate (xs : List T) (n : Int) : List T := take xs n

section
variable [BEq T]

def contains (xs : List T) (x : T) : Bool := Id.run (any xs fun y => y == x)

def indexOf (xs : List T) (x : T) : Option Int := Id.run (findIndex xs fun y => y == x)

def deduped (xs : List T) : List T := Id.run do
  let mut out := []
  for x in xs do
    if last out != some x then out := push out x
  return out

def startsWith (xs pre : List T) : Bool := take xs (len pre) == pre

def endsWith (xs suffix : List T) : Bool := takeLast xs (len suffix) == suffix

def distinct (xs : List T) : List T := Id.run do
  let mut seen : Map T Unit := Maps.new
  let mut out := []
  for x in xs do
    if !Maps.contains seen x then
      seen := Maps.insert seen x ()
      out := push out x
  return out

end

section
variable [Ord T]

/-- `xs.min()`. -/
def min' (xs : List T) : Option T := Id.run (minBy xs fun x => x)

/-- `xs.max()`. -/
def max' (xs : List T) : Option T := Id.run (maxBy xs fun x => x)

def isSorted (xs : List T) : Bool := Id.run do
  let mut previous : Option T := none
  for x in xs do
    if previous.any fun p => compare p x = .gt then return false
    previous := some x
  return true

end

end Stilt.Library.Lists
