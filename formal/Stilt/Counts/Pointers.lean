/-!
# Pointers into values, and headers kept in variables

A release build keeps the header of a list, its address and its length, in C variables, so that a
loop reads it once (`compiler/stilt-codegen-c/src/lists.rs`). A write may put another list in the
place that held this one, since a list that something else holds is copied first. Then the
variables must be given up, or the code goes on with the old list.

A write goes through a pointer, and a value of several words, such as a tuple, a record or an
array, has a pointer to each of its words, made from the pointer to its first. So the build says of
each pointer where it may lead, its **origin**: to one place, to any word of one value, into an
object, or anywhere. A write gives up every place that its pointer's origin has (`Origin.has`), and
that is the condition that makes it right: a build that took a pointer to lead to a value's first
word only went on with the old list after a write to the second's.

A statement here runs with what the build knows before it, `Known`. A build that keeps no header is
one that knows nothing, so `Stilt.Counts.Headers` says that the two do the same.

Left out: the counts and what is freed, which `Stilt.Counts.Runs` covers. A test says whether
something else holds a list, and may be any that is right. The elements of a list are at its
address here, where the runtime moves them as the list grows, and gives the variables their new
address with the new length.
-/

namespace Stilt

namespace Counts

namespace Headers

/-- Where a word is in memory: a **place** of the function, or an element of a list. -/
inductive Loc where
  | place (p : Nat)
  | elem (a i : Nat)
deriving DecidableEq, Repr

/-- What a word holds: a number, the address of a list, or a pointer, which only registers hold. -/
inductive Datum where
  | num (n : Nat)
  | list (a : Nat)
  | ptr (l : Loc)
deriving DecidableEq, Repr

/-- `f` with `v` at `k`. -/
def put {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun j => if j = k then v else f j

/-- The memory of a call: its places, its registers, and the lists, by their address. -/
structure Mem where
  places : Nat → Datum
  regs : Nat → Datum
  lists : List (List Datum)

namespace Mem

def read (m : Mem) : Loc → Option Datum
  | .place p => some (m.places p)
  | .elem a i => m.lists[a]? >>= (·[i]?)

def write (m : Mem) (l : Loc) (v : Datum) : Option Mem :=
  match l with
  | .place p => some { m with places := put m.places p v }
  | .elem a i => do
    let xs ← m.lists[a]?
    if i < xs.length then some { m with lists := m.lists.set a (xs.set i v) } else none

def setReg (m : Mem) (d : Nat) (v : Datum) : Mem := { m with regs := put m.regs d v }

/-- A header: a list's address and its length. -/
def header (m : Mem) : Datum → Option (Nat × Nat)
  | .list a => (m.lists[a]?).map fun xs => (a, xs.length)
  | _ => none

def ptr (m : Mem) (x : Nat) : Option Loc :=
  match m.regs x with
  | .ptr l => some l
  | _ => none

def number (m : Mem) (x : Nat) : Option Nat :=
  match m.regs x with
  | .num n => some n
  | _ => none

/-- What a register holds, for a word of memory: memory holds no pointer. -/
def word (m : Mem) (x : Nat) : Option Datum :=
  match m.regs x with
  | .ptr _ => none
  | v => some v

/-- The list at `l` replaced by a copy of it. -/
def copyAt (m : Mem) (l : Loc) : Option Mem :=
  match m.read l with
  | some (.list a) =>
    match m.lists[a]? with
    | some xs => { m with lists := m.lists ++ [xs] }.write l (.list m.lists.length)
    | none => none
  | _ => none

end Mem

/-- A statement. `d` is the register it sets, and `x` holds a pointer. -/
inductive Move where
  | num (d n : Nat)
  /-- `d = y + z`. -/
  | add (d y z : Nat)
  /-- `d = y`. -/
  | copy (d y : Nat)
  /-- `d = &p`. -/
  | addr (d p : Nat)
  /-- `d = x + n`, `n` words further in the same value: a field. -/
  | field (d x n : Nat)
  /-- `d = x + y`, at an index that the program computes: an element of an array. -/
  | index (d x y : Nat)
  /-- `d = *x`. -/
  | load (d x : Nat)
  /-- `*x = y`. -/
  | store (x y : Nat)
  /-- `d = y[z]`, of the list that `y` holds. -/
  | get (d y z : Nat)
  /-- `d = &(*x)[y]`, for a write: the list is copied first when something else holds it. -/
  | slot (d x y : Nat)
  /-- `(*x).push(y)`, with the same test. -/
  | push (x y : Nat)
  | jump (l : Nat)
  /-- Goes to `l` when `y` isn't 0. -/
  | branch (y l : Nat)
deriving Repr

/-! ## Where pointers lead -/

/-- Where a pointer may lead, as far as the headers need to know. -/
inductive Origin where
  | place (p : Nat)
  /-- Any word of the value whose first word this is. -/
  | within (first : Nat)
  /-- Into an object: to no place. -/
  | apart
  | unknown
deriving DecidableEq, Repr

/-- The values of a frame: the first word of the value that each place is a word of. -/
abbrev Values := Nat → Nat

/-- Whether a pointer of this origin may lead to `l`. -/
def Origin.has (first : Values) : Origin → Loc → Bool
  | .place p, l => l == .place p
  | .within g, .place q => first q == g
  | .within _, .elem _ _ => false
  | .apart, .place _ => false
  | .apart, .elem _ _ => true
  | .unknown, _ => true

/-- Whether an origin has every location that another has. -/
def Origin.le (first : Values) : Origin → Origin → Bool
  | _, .unknown => true
  | .place p, o => o.has first (.place p)
  | o, o' => o == o'

/-- The origin of a pointer `n` words past one of this origin, in the same value. -/
def Origin.past (first : Values) (n : Nat) : Origin → Origin
  | .place p => if first (p + n) = first p then .place (p + n) else .within (first p)
  | o => o

/-- The origin of a pointer to any word of the value that one of this origin points into. -/
def Origin.any (first : Values) : Origin → Origin
  | .place p => .within (first p)
  | o => o

/-- The place that a pointer always leads to. -/
def Origin.place? : Origin → Option Nat
  | .place p => some p
  | _ => none

/-- What an analysis says of a function: the origin of each register's pointers. -/
abbrev Origins := Nat → Origin

/-- What the origins must say of a statement: that of each register it sets has everywhere
that the pointer may lead to. -/
def Origins.Fits (first : Values) (org : Origins) : Move → Bool
  | .copy d y => (org y).le first (org d)
  | .addr d p => (Origin.place p).le first (org d)
  | .field d x n => ((org x).past first n).le first (org d)
  | .index d x _ => ((org x).any first).le first (org d)
  | .slot d _ _ => Origin.apart.le first (org d)
  | _ => true

/-! ## What a build knows -/

/-- A list whose header variables hold: a place's, or the one that a register holds. -/
inductive Key where
  | place (p : Nat)
  | reg (y : Nat)
deriving DecidableEq, Repr

/-- What a build knows before a statement: the lists whose headers its variables hold, and the
registers that hold what a place holds, since nothing changed it. -/
structure Known where
  held : List Key := []
  copies : List (Nat × Nat) := []
deriving DecidableEq, Repr

namespace Known

/-- Forgets what the register `d` held. -/
def forget (k : Known) (d : Nat) : Known :=
  ⟨k.held.filter (· ≠ .reg d), k.copies.filter (·.1 ≠ d)⟩

/-- Whether a header is of a place that `p` names. -/
def _root_.Stilt.Counts.Headers.Key.at (p : Nat → Bool) : Key → Bool
  | .place q => p q
  | .reg _ => false

/-- Forgets the list of each place that `p` names. -/
def forgetPlaces (k : Known) (p : Nat → Bool) : Known :=
  ⟨k.held.filter (!·.at p), k.copies.filter (!p ·.2)⟩

/-- Forgets the headers of the lists that registers hold. -/
def forgetRegs (k : Known) : Known := { k with held := k.held.filter (·.at fun _ => true) }

def hold (k : Known) (key : Key) : Known := { k with held := key :: k.held }

/-- The key of the list that a register holds: the place that it was read from, or itself. -/
def key (k : Known) (y : Nat) : Key :=
  match k.copies.lookup y with
  | some p => .place p
  | none => .reg y

/-- What is known once a write went through a pointer of this origin, whose list's header the
variables then hold if its place is known. -/
def written (first : Values) (o : Origin) (k : Known) : Known :=
  let k := k.forgetPlaces fun q => o.has first (.place q)
  match o.place? with
  | some p => k.hold (.place p)
  | none => k

/-- What is known after a statement. -/
def after (first : Values) (org : Origins) (k : Known) : Move → Known
  | .num d _ | .add d _ _ | .copy d _ | .addr d _ | .field d _ _ | .index d _ _ => k.forget d
  | .load d x =>
    match (org x).place? with
    | some p => { k.forget d with copies := (d, p) :: (k.forget d).copies }
    | none => k.forget d
  | .store x _ => k.forgetPlaces fun q => (org x).has first (.place q)
  | .get d y _ => (k.hold (k.key y)).forget d
  | .slot d x _ => (k.written first (org x)).forget d
  | .push x _ => k.forgetRegs.written first (org x)
  | .jump _ | .branch _ _ => k

end Known

/-! ## Runs -/

/-- The variables that hold headers. -/
abbrev Vars := Key → Nat × Nat

/-- What a function's code is made with: where its values are, what it knows of its pointers, and
its test of a write, whether nothing else holds the list at a location. -/
structure Build where
  first : Values
  org : Origins
  test : Mem → Loc → Bool

namespace Build

variable (B : Build)

/-- The header of the list `v`, whose key is `key`: from its variables when they hold it. -/
def headerOf (k : Known) (h : Vars) (m : Mem) (key : Key) (v : Datum) : Option (Nat × Nat) :=
  if key ∈ k.held then some (h key) else m.header v

/-- The header of the list `v` at the location that `x` leads to. -/
def headerAt (k : Known) (h : Vars) (m : Mem) (x : Nat) (v : Datum) : Option (Nat × Nat) :=
  match (B.org x).place? with
  | some p => headerOf k h m (.place p) v
  | none => m.header v

/-- The list that `x` leads to, for a write: copied first when something else holds it. Gives its
header. -/
def own (k : Known) (m : Mem) (h : Vars) (x : Nat) : Option (Mem × (Nat × Nat)) := do
  let l ← m.ptr x
  if B.test m l then some (m, ← B.headerAt k h m x (← m.read l))
  else
    let m ← m.copyAt l
    some (m, ← m.header (← m.read l))

/-- The variables, given the header of the list that `x` leads to. -/
def keep (h : Vars) (x : Nat) (hd : Nat × Nat) : Vars :=
  match (B.org x).place? with
  | some p => put h (.place p) hd
  | none => h

/-- The pointer `n` words past `l`, in the same value. -/
def past (l : Loc) (n : Nat) : Option Loc :=
  match l with
  | .place p => if B.first (p + n) = B.first p then some (.place (p + n)) else none
  | .elem a i => some (.elem a (i + n))

/-- What a statement does, when the build knows `k` before it. -/
def exec (k : Known) (i : Move) (m : Mem) (h : Vars) : Option (Mem × Vars) :=
  match i with
  | .num d n => some (m.setReg d (.num n), h)
  | .add d y z => do some (m.setReg d (.num ((← m.number y) + (← m.number z))), h)
  | .copy d y => some (m.setReg d (m.regs y), h)
  | .addr d p => some (m.setReg d (.ptr (.place p)), h)
  | .field d x n => do some (m.setReg d (.ptr (← B.past (← m.ptr x) n)), h)
  | .index d x y => do some (m.setReg d (.ptr (← B.past (← m.ptr x) (← m.number y))), h)
  | .load d x => do some (m.setReg d (← m.read (← m.ptr x)), h)
  | .store x y => do some (← m.write (← m.ptr x) (← m.word y), h)
  | .get d y z => do
    let n ← m.number z
    let hd ← headerOf k h m (k.key y) (m.regs y)
    if n < hd.2 then some (m.setReg d (← m.read (.elem hd.1 n)), put h (k.key y) hd) else none
  | .slot d x y => do
    let n ← m.number y
    let (m, hd) ← B.own k m h x
    if n < hd.2 then some (m.setReg d (.ptr (.elem hd.1 n)), B.keep h x hd) else none
  | .push x y => do
    let v ← m.word y
    let (m, hd) ← B.own k m h x
    let xs ← m.lists[hd.1]?
    some ({ m with lists := m.lists.set hd.1 (xs.take hd.2 ++ [v]) }, B.keep h x (hd.1, hd.2 + 1))
  | .jump _ | .branch _ _ => some (m, h)

/-- Where a statement at `pc` goes. -/
def next (i : Move) (m : Mem) (pc : Nat) : Option Nat :=
  match i with
  | .jump l => some l
  | .branch y l => do some (if (← m.number y) = 0 then pc + 1 else l)
  | _ => some (pc + 1)

/-- A run of `n` steps from the place `pc`, when the build knows `know pc` before the statement at
`pc`. It stays at the end of the code once there. -/
def run (code : List Move) (know : Nat → Known) : Nat → Nat → Mem → Vars → Option (Nat × Mem)
  | 0, pc, m, _ => some (pc, m)
  | n + 1, pc, m, h =>
    match code[pc]? with
    | none => some (pc, m)
    | some i => do
      let to ← next i m pc
      let (m, h) ← B.exec (know pc) i m h
      run code know n to m h

/-- Where a statement at `pc` may go. -/
def targets (i : Move) (pc : Nat) : List Nat :=
  match i with
  | .jump l => [l]
  | .branch _ l => [pc + 1, l]
  | _ => [pc + 1]

/-- What the analysis must say: at the start it knows nothing, and before each statement no more
than after each that may come before it. -/
structure Fits (code : List Move) (know : Nat → Known) : Prop where
  start : know 0 = {}
  origins : ∀ i ∈ code, B.org.Fits B.first i
  flows : ∀ pc i, code[pc]? = some i → ∀ to ∈ targets i pc,
    (know to).held ⊆ ((know pc).after B.first B.org i).held ∧
      (know to).copies ⊆ ((know pc).after B.first B.org i).copies

/-- A test is right when it says that nothing else holds a list only if no other place does. -/
def Sound : Prop := ∀ m l a p, B.test m l = true → m.read l = some (.list a) →
  m.places p = .list a → l = .place p

end Build

end Headers

end Counts

end Stilt
