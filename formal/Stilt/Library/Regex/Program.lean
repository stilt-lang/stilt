import Stilt.Library.Base

/-!
# The programs of regular expressions

The instructions that `emit` of `std.regex` writes for a parsed pattern, and the size of a
pattern (std.regex, std.regex-syntax).

An instruction's address is a natural number. The `-1` that the source writes in a fork or a
jump until it knows the address is 0 here, and the `-1` of a quantifier without an upper bound
is `none`. The source has no instruction of its own for the start and the end of a repetition
that may match nothing: `enter` is its `Jump(-1)`, and `leave e` its `Split(-1, e)`.
-/

namespace Stilt.Library.Regex

inductive Op where
  | cls (ranges : List (Nat × Nat))
  | split (first second : Nat)
  | jump (to : Nat)
  | save (slot : Nat)
  | assert (which : Nat)
  | enter
  | leave (stop : Nat)
  | done
  deriving DecidableEq, Repr

inductive Node where
  | empty
  | chars (ranges : List (Nat × Nat))
  | seq (items : List Node)
  | either (options : List Node)
  | group (index : Nat) (inner : Node)
  | rep (inner : Node) (min : Nat) (max : Option Nat) (greedy : Bool)
  | test (which : Nat)

/-- `choice(take, skip, greedy)`. -/
def choice (take skip : Nat) (greedy : Bool) : Op :=
  if greedy then .split take skip else .split skip take

mutual

/-- Whether a pattern may match nothing, its assertions holding or not. The parser gives at
least one alternative. -/
def nullable : Node → Bool
  | .empty | .test _ => true
  | .chars _ => false
  | .seq items => allNullable items
  | .either options => anyNullable options
  | .group _ inner => nullable inner
  | .rep inner min _ _ => min == 0 || nullable inner

def allNullable : List Node → Bool
  | [] => true
  | n :: ns => nullable n && allNullable ns

def anyNullable : List Node → Bool
  | [] => true
  | [n] => nullable n
  | n :: o :: ns => nullable n || anyNullable (o :: ns)

end

/-- `max != min && max != 1 && nullable(inner)`: whether a repetition that matched nothing goes to
the end of its quantifier by an instruction of its own. -/
def marks (inner : Node) (min : Nat) (max : Option Nat) : Bool :=
  decide (max ≠ some min) && decide (max ≠ some 1) && nullable inner

/-- A program, and the addresses in it that wait for the end of a quantifier: those of the
forks, with `true`, and of the ends of repetitions. -/
abbrev Open := List Op × List (Nat × Bool)

/-- `once(inner, ends, inout program, inout open)`, where `f` is `emit(inner, inout program)`. -/
def emitOnce (f : List Op → List Op) (ends : Bool) (st : Open) : Open :=
  if ends then
    let p := f (st.1 ++ [.enter])
    (p ++ [.leave 0], st.2 ++ [(p.length, false)])
  else (f st.1, st.2)

/-- `fork(inout program, inout open)`. -/
def emitFork (st : Open) : Open := (st.1 ++ [.split 0 0], st.2 ++ [(st.1.length, true)])

/-- `for k in 1..=min { once(inner, ends && k == min, inout program, inout open) }`. -/
def emitRequired (f : List Op → List Op) (ends : Bool) : Nat → Open → Open
  | 0, st => st
  | 1, st => emitOnce f ends st
  | n + 2, st => emitRequired f ends (n + 1) (emitOnce f false st)

/-- The loop over the copies that each fork to the end. -/
def emitForks (f : List Op → List Op) (ends : Bool) : Nat → Open → Open
  | 0, st => st
  | n + 1, st => emitForks f ends n (emitOnce f ends (emitFork st))

/-- What the last loop of `repeated` writes at an address, given the end. -/
def fill (stop : Nat) (greedy : Bool) (p : List Op) (o : Nat × Bool) : List Op :=
  p.set o.1 (if o.2 then choice (o.1 + 1) stop greedy else .leave stop)

/-- `repeated(inner, min, max, greedy, inout program)`. -/
def emitRepeated (f : List Op → List Op) (ends : Bool) (min : Nat) (max : Option Nat)
    (greedy : Bool) (p : List Op) : List Op :=
  let st := emitRequired f ends min (p, [])
  let st := match max with
    | none =>
      let r := emitOnce f ends (emitFork st)
      (r.1 ++ [Op.jump st.1.length], r.2)
    | some max => emitForks f ends (max - min) st
  st.2.foldl (fill st.1.length greedy) st.1

mutual

/-- `emit(node, inout program)`, as the program it leaves. -/
def emit : Node → List Op → List Op
  | .empty, p => p
  | .chars rs, p => p ++ [.cls rs]
  | .seq items, p => emitSeq items p
  | .either options, p =>
    let r := emitEither options p []
    r.2.foldl (fun q j => q.set j (Op.jump r.1.length)) r.1
  | .group index inner, p => emit inner (p ++ [.save (2 * index)]) ++ [.save (2 * index + 1)]
  | .rep inner min max greedy, p =>
    emitRepeated (emit inner) (marks inner min max) min max greedy p
  | .test w, p => p ++ [.assert w]

def emitSeq : List Node → List Op → List Op
  | [], p => p
  | item :: items, p => emitSeq items (emit item p)

/-- The loop of `either`, with the addresses of the jumps to the end. -/
def emitEither : List Node → List Op → List Nat → List Op × List Nat
  | [], p, jumps => (p, jumps)
  | [option], p, jumps => (emit option p, jumps)
  | option :: o :: options, p, jumps =>
    let q := emit option (p ++ [.split 0 0])
    emitEither (o :: options)
      ((q ++ [Op.jump 0]).set p.length (.split (p.length + 1) (q.length + 1)))
      (jumps ++ [q.length])

end

mutual

/-- `size(node)`. The source adds without passing the largest `i64`. -/
def size : Node → Nat
  | .empty => 0
  | .chars _ | .test _ => 1
  | .seq items => sizes items
  | .either options => 2 * options.length + sizes options
  | .group _ inner => size inner + 2
  | .rep inner min max _ => (Nat.min (size inner) 100000 + 1) * Nat.min (max.getD (min + 1)) 1001 + 1

def sizes : List Node → Nat
  | [] => 0
  | n :: ns => size n + sizes ns

end

end Stilt.Library.Regex
