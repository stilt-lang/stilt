import Stilt.Library.Regex.Program
import Stilt.Library.Regex.Machine

/-!
# The matches of a pattern, in the order it prefers

`choices` gives the matches of a pattern as the Reference orders them (std.regex-matching),
from the parsed pattern alone. The pattern prefers an alternative over those after it, a greedy
quantifier's next repetition over stopping, and a lazy quantifier's stopping over its next
repetition. A repetition that matched nothing ends its quantifier.
-/

namespace Stilt.Library.Regex

/-- What follows a part of a pattern: the matches that go on from a position with what the
groups hold so far. -/
abbrev Cont := Nat → Slots → List Slots

/-- At most `n` more repetitions of `f`, then `k`. -/
def atMost (f : Cont → Cont) (greedy : Bool) (k : Cont) : Nat → Cont
  | 0 => k
  | n + 1 => fun i s =>
    let more := f (fun j s => if j = i then k j s else atMost f greedy k n j s) i s
    if greedy then more ++ k i s else k i s ++ more

/-- `n` repetitions of `f`, then `rest`, or `k` after one that matched nothing. -/
def atLeast (f : Cont → Cont) (rest k : Cont) : Nat → Cont
  | 0 => rest
  | n + 1 => fun i s => f (fun j s => if j = i then k j s else atLeast f rest k n j s) i s

variable (points : List Nat)

mutual

/-- The matches of a pattern from a position, each gone on with by `k`, in the order of
preference. A quantifier without an upper bound has as many repetitions as the text has scalar
values, and one, which is no bound, since each but the last takes at least one. There is at
least one alternative. -/
def choices : Node → Cont → Cont
  | .empty, k => k
  | .chars rs, k => fun i s => if hit points rs i then k (i + 1) s else []
  | .seq items, k => choicesSeq items k
  | .either options, k => choicesEither options k
  | .group index inner, k => fun i s =>
    choices inner (fun j s => k j (s.set (2 * index + 1) (some j))) i (s.set (2 * index) (some i))
  | .rep inner min none greedy, k =>
    atLeast (choices inner) (atMost (choices inner) greedy k (points.length + 1)) k min
  | .rep inner min (some max) greedy, k =>
    atLeast (choices inner) (atMost (choices inner) greedy k (max - min)) k min
  | .test w, k => fun i s => if holds w points i then k i s else []

def choicesSeq : List Node → Cont → Cont
  | [], k => k
  | n :: ns, k => choices n (choicesSeq ns k)

def choicesEither : List Node → Cont → Cont
  | [], k => k
  | [n], k => choices n k
  | n :: o :: ns, k => fun i s => choices n k i s ++ choicesEither (o :: ns) k i s

end

mutual

/-- Whether a pattern may match nothing, its assertions holding or not. -/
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

mutual

/-- Whether each part that a pattern repeats more than once takes at least one scalar value. -/
def plain : Node → Bool
  | .empty | .chars _ | .test _ => true
  | .seq items => allPlain items
  | .either options => allPlain options
  | .group _ inner => plain inner
  | .rep inner _ none _ => plain inner && !nullable inner
  | .rep inner min (some max) _ =>
    plain inner && (!nullable inner || (decide (min ≤ 1) && decide (max ≤ 1)))

def allPlain : List Node → Bool
  | [] => true
  | n :: ns => plain n && allPlain ns

end

/-! ## The code leads to the choices -/

/-- Where a part of a pattern may stop from `i`: after it, or at it when it may match nothing. -/
def Next (null : Bool) (i j : Nat) : Prop := i < j ∧ j ≤ points.length ∨ j = i ∧ null = true

variable (P : List Op) in
/-- The program holds the instructions `c` from the address `b` on. -/
def Here (b : Nat) (c : List Op) : Prop := ∀ n, n < c.length → P[b + n]? = c[n]?

variable {P : List Op} {points : List Nat}

theorem here_cons {b : Nat} {op : Op} {c : List Op} (h : Here P b (op :: c)) :
    P[b]? = some op ∧ Here P (b + 1) c := by
  refine ⟨h 0 (by simp), fun n hn => ?_⟩
  have := h (n + 1) (by simp only [List.length_cons]; omega)
  rw [show b + 1 + n = b + (n + 1) by omega, this]; rfl

theorem here_append {b : Nat} {c d : List Op} (h : Here P b (c ++ d)) :
    Here P b c ∧ Here P (b + c.length) d := by
  constructor
  · intro n hn
    rw [h n (by rw [List.length_append]; omega), List.getElem?_append_left hn]
  · intro n hn
    rw [show b + c.length + n = b + (c.length + n) by omega,
      h _ (by rw [List.length_append]; omega), List.getElem?_append_right (by omega)]
    congr 1; omega

theorem Next.trans {m n : Bool} {i j l : Nat} (h : Next points m i j) (h' : Next points n j l) :
    Next points (m && n) i l := by
  unfold Next at *
  rcases h with h | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨rfl, rfl⟩
  · exact .inl (by omega)
  · exact .inl h
  · exact .inl h'
  · exact .inr ⟨rfl, rfl⟩

theorem Next.weak {m n : Bool} {i j : Nat} (h : Next points m i j) (hm : m = true → n = true) :
    Next points n i j := by
  rcases h with h | ⟨rfl, h⟩
  · exact .inl h
  · exact .inr ⟨rfl, hm h⟩

end Stilt.Library.Regex
