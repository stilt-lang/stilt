import Stilt.Arrays.Patterns

/-!
# The sizes of arrays

An array's size is an `i64`, and a negative one written as the argument of `Array` is an error
there. One that reaches `Array` through a value parameter isn't, and makes a type that no value
has: no literal has its length, `from_list` gives `None`, and `fill` panics (generics.array-sizes).

An `Array<T, n>` is here the record `std.array.Array` at the arguments `T` and `n`, as a program
writes it, where the calculus names each array's record by its own text (`arrayName`).
-/

namespace Stilt

/-- The native type `Array<T, n: i64>` of `std.array`. -/
def arrayItem : Name := "std.array.Array"

abbrev Ty.array (τ : Ty) (n : Int) : Ty := .record arrayItem [τ, .value (.int .i64 n)]

/-- The size that a type's arguments give `Array`, when it is a negative number. -/
def negativeSize (R : Name) : List Ty → List Int
  | [_, .value (.int _ n)] => if R = arrayItem ∧ n < 0 then [n] else []
  | _ => []

mutual

/-- The negative sizes that a type writes for `Array`, at every depth, each E0347 at the argument
(generics.array-sizes). A constant named there stands for its value
(generics.constant-arguments). An argument written for another type's parameter is none of
them, wherever that type passes it on. -/
def Ty.negativeSizes : Ty → List Int
  | .record R τs => negativeSize R τs ++ tysNegativeSizes τs
  | .variant _ τs | .tuple τs => tysNegativeSizes τs
  | .list τ | .set τ | .view τ | .shared τ => τ.negativeSizes
  | .map κ τ => κ.negativeSizes ++ τ.negativeSizes
  | .fn ps r ρ => paramTysNegativeSizes ps ++ r.negativeSizes ++ ρ.negativeSizes
  | _ => []

def tysNegativeSizes : List Ty → List Int
  | [] => []
  | τ :: τs => τ.negativeSizes ++ tysNegativeSizes τs

def paramTysNegativeSizes : List (Mode × Ty) → List Int
  | [] => []
  | (_, τ) :: ps => τ.negativeSizes ++ paramTysNegativeSizes ps

def Row.negativeSizes : Row → List Int
  | ⟨_, some E, _, _, _⟩ => E.negativeSizes
  | ⟨_, none, _, _, _⟩ => []

end

/-- The column of a type: an array as one, with its size, and any other type as itself. -/
def Column.of : Ty → Column
  | .record R [τ, size] => if R = arrayItem then .array (Column.of τ) size else .other (.record R [τ, size])
  | τ => .other τ

/-! ## What makes an array -/

/-- `array.fill(x)` at `Array<T, n>`: `n` copies of `x`, or a panic with `bounds` when `n` is
negative. -/
def arrayFill (n : Int) (x : Value) : Except PanicKind (List Value) :=
  if n < 0 then .error .bounds else .ok (List.replicate n.toNat x)

/-- `array.from_list(xs)` at `Option<Array<T, n>>`: the elements of `xs`, unless there aren't `n`. -/
def arrayFromList (n : Int) (xs : List Value) : Option (List Value) :=
  if (xs.length : Int) = n then some xs else none

variable {D : Decls} {η : REnv}

/-- What `fill` and `from_list` give has exactly `n` elements, each a value of the element's type. -/
theorem arrays_made {σ : Column} {n : Int} :
    (∀ x vs, arrayFill n x = .ok vs → σ.Holds D η x → Column.Holds D η (.array σ (.value (.int .i64 n))) (.list vs)) ∧
      ∀ xs vs, arrayFromList n xs = some vs → (∀ x ∈ xs, σ.Holds D η x) →
        Column.Holds D η (.array σ (.value (.int .i64 n))) (.list vs) := by
  constructor
  · intro x vs h hx
    unfold arrayFill at h
    split at h <;> cases h
    refine ⟨_, rfl, by rw [List.length_replicate]; omega, fun y hy => ?_⟩
    rw [(List.mem_replicate.1 hy).2]; exact hx
  · intro xs vs h hx
    unfold arrayFromList at h
    split at h <;> cases h
    exact ⟨_, rfl, ‹_›, hx⟩

/-- **A negative size makes a type that no value has** (generics.array-sizes): no list of elements,
as a literal writes one, is an array of that size, `from_list` gives `None`, and `fill` panics with
`bounds`. -/
theorem negative_size {n : Int} (hn : n < 0) :
    (∀ (σ : Column) (v : Value), ¬ Column.Holds D η (.array σ (.value (.int .i64 n))) v) ∧
      (∀ xs, arrayFromList n xs = none) ∧ ∀ x, arrayFill n x = .error .bounds := by
  refine ⟨fun σ v => no_array_of_negative hn v, fun xs => ?_, fun x => ?_⟩
  · unfold arrayFromList; rw [ite_eq_right (by omega)]
  · unfold arrayFill; rw [ite_eq_left hn]

end Stilt
