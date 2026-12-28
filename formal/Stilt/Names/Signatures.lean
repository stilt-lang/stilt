/-!
# What a public signature names

A private type or trait can't appear in a signature that other modules see
(program.private-in-signatures, E0214). This file proves what the rule gives: whatever a
module reaches from the `pub` items of another, through the types that their signatures
name, and those that these types' own signatures name, is `pub` (`reached_pub`). So every
type that a caller can come to hold is one that it can write.
-/

namespace Stilt.Names.Signatures

/-- A type, a trait or an item with a signature, known by a number: whether it is `pub`, and
the types and traits that its signature names. A function's are those of its generics,
parameters, return type and row, a type's those of its fields and payloads, and a trait's
those of its methods (program.private-in-signatures). -/
structure Named where
  isPub : Bool
  names : List Nat
  deriving Repr

/-- The items of a program. -/
abbrev Items := Nat → Named

/-- No error E0214: a `pub` item's signature names only what is `pub`. -/
def Clean (items : Items) : Prop :=
  ∀ i, (items i).isPub = true → ∀ j ∈ (items i).names, (items j).isPub = true

/-- What signatures reach from an item. -/
inductive Reached (items : Items) (i : Nat) : Nat → Prop
  | start : Reached items i i
  | step {j k} : Reached items i j → k ∈ (items j).names → Reached items i k

/-- From a `pub` item, signatures reach only `pub` ones. The rule is `Clean`, and this is
what it gives, however many signatures lie between (program.private-in-signatures).

Missing from program.private-in-signatures: the place of E0214. -/
theorem reached_pub {items : Items} (h : Clean items) {i j : Nat} (hi : (items i).isPub = true)
    (hj : Reached items i j) : (items j).isPub = true := by
  induction hj with
  | start => exact hi
  | step _ hk ih => exact h _ ih _ hk

/-- Without the rule, a caller comes to hold a value of a type that it can't name. -/
def leaking : Items
  | 0 => ⟨true, [1]⟩
  | _ => ⟨false, []⟩

example : ¬Clean leaking := fun h => absurd (h 0 rfl 1 (by simp [leaking])) (by simp [leaking])

end Stilt.Names.Signatures
