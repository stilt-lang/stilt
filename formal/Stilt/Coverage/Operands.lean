import Stilt.Ops

/-!
# The errors of an operator's operands

`report` gives the errors that chapter 8 reports for a binary operator whose operands' types are
known: E0317 at the operation when the operator isn't defined on the left one's type, E0311 at the
operand that doesn't have the type the operator requires, and E0318 for a comparison whose type
has no `Eq` or `Ord` (expressions.left-operand-first to expressions.mismatch-first).

`report_nil_iff` proves that these rules are the calculus's: they report nothing exactly when it has
an operation of those operands. `report_one` proves that at most one error comes of an operator but
`&&` and `||`, which check each operand on its own and may give two (`logical_two`).

What this leaves out: an operand whose type is still open, which takes inference
(expressions.open-left-operand), and `%` on floats, which the calculus has no operation for.
-/

namespace Stilt.Coverage

/-- A binary operator, as written. -/
inductive Binary where
  | arith (o : Arith)
  | wrapping (o : Wrapping)
  | shift (o : Shift)
  | bitwise (o : Bitwise)
  | compare (c : Cmp)
  /-- `&&` and `||`. -/
  | logical

/-- An error of an operator. -/
inductive Report where
  /-- E0317, at the operation. -/
  | undefined
  /-- E0311, at the left operand. -/
  | left
  /-- E0311, at the right operand. -/
  | right
  /-- E0318, at the operation. -/
  | noImpl
  deriving DecidableEq

/-- Whether a type is an integer type. -/
def isInt : Ty → Bool
  | .int _ => true
  | _ => false

/-- Whether a type is a numeric type. -/
def isNumeric : Ty → Bool
  | .int _ | .float _ => true
  | _ => false

/-- Whether an operator other than a comparison is defined on the type of its left operand
(chapter 6). -/
def Binary.defined : Binary → Ty → Bool
  | .arith _, σ => isNumeric σ
  | _, σ => isInt σ

/-- The errors of `σ op τ`, where `impl` says whether a type has the trait that a comparison calls. -/
def report (impl : Ty → Prop) [DecidablePred impl] [DecidableEq Ty] : Binary → Ty → Ty → List Report
  | .logical, σ, τ => (if σ = .bool then [] else [.left]) ++ (if τ = .bool then [] else [.right])
  | .shift o, σ, τ => if (Binary.shift o).defined σ then (if isInt τ then [] else [.right]) else [.undefined]
  | .compare _, σ, τ => if τ ≠ σ then [.right] else if isNumeric σ ∨ impl σ then [] else [.noImpl]
  | b, σ, τ => if b.defined σ then (if τ = σ then [] else [.right]) else [.undefined]

section

variable {impl : Ty → Prop} [DecidablePred impl] [DecidableEq Ty]

/-- The calculus's operations that an operator but a comparison and `&&` and `||` stands for. -/
def Binary.Stands : Binary → Op → Prop
  | .arith o, op => (∃ k, op = .arith o k) ∨ ∃ f, op = .farith o f
  | .wrapping o, op => ∃ k, op = .wrapping o k
  | .shift o, op => ∃ k k', op = .shift o k k'
  | .bitwise o, op => ∃ k, op = .bitwise o k
  | _, _ => False

/-- **An operator has no error exactly when the calculus has an operation of its operands**
(expressions.left-operand-first, expressions.right-operand, numbers.no-implicit-conversions). -/
theorem report_nil_iff {b : Binary} {σ τ : Ty} (hc : ∀ c, b ≠ .compare c) (hl : b ≠ .logical)
    (hr : b ≠ .arith .rem) : report impl b σ τ = [] ↔ ∃ op ρ, b.Stands op ∧ Op.Sig op [σ, τ] ρ := by
  constructor
  · intro h
    cases b with
    | compare c => exact absurd rfl (hc c)
    | logical => exact absurd rfl hl
    | arith o =>
      have ho : o ≠ .rem := fun h => hr (h ▸ rfl)
      simp only [report] at h
      split at h
      · split at h
        · rename_i hd he
          subst he
          cases τ <;> simp only [Binary.defined, isNumeric, Bool.false_eq_true] at hd
          · exact ⟨_, _, .inl ⟨_, rfl⟩, .arith⟩
          · exact ⟨_, _, .inr ⟨_, rfl⟩, .farith ho⟩
        · exact nomatch h
      · exact nomatch h
    | wrapping o | bitwise o =>
      simp only [report] at h
      split at h
      · split at h
        · rename_i hd he
          subst he
          cases τ <;> simp only [Binary.defined, isInt, Bool.false_eq_true] at hd
          first | exact ⟨_, _, ⟨_, rfl⟩, .wrapping⟩ | exact ⟨_, _, ⟨_, rfl⟩, .bitwise⟩
        · exact nomatch h
      · exact nomatch h
    | shift o =>
      simp only [report] at h
      split at h
      · split at h
        · rename_i hd he
          cases σ <;> simp only [Binary.defined, isInt, Bool.false_eq_true] at hd
          cases τ <;> simp only [isInt, Bool.false_eq_true] at he
          exact ⟨_, _, ⟨_, _, rfl⟩, .shift⟩
        · exact nomatch h
      · exact nomatch h
  · rintro ⟨op, ρ, hs, h⟩
    cases b with
    | compare c => exact absurd rfl (hc c)
    | logical => exact absurd rfl hl
    | arith o =>
      rcases hs with ⟨k, rfl⟩ | ⟨f, rfl⟩ <;> cases h <;> simp [report, Binary.defined, isNumeric]
    | wrapping o | bitwise o => obtain ⟨k, rfl⟩ := hs; cases h; simp [report, Binary.defined, isInt]
    | shift o => obtain ⟨k, k', rfl⟩ := hs; cases h; simp [report, Binary.defined, isInt]

/-- **An operator but `&&` and `||` has one error at most** (expressions.left-operand-first). -/
theorem report_one {b : Binary} {σ τ : Ty} (hl : b ≠ .logical) : (report impl b σ τ).length ≤ 1 := by
  cases b with
  | logical => exact absurd rfl hl
  | _ => simp only [report]; repeat' split
         all_goals simp

/-- **On a type that the operator isn't defined on, the error is E0317, whatever the right operand's
type** (expressions.left-operand-first). -/
theorem left_first {b : Binary} {σ : Ty} (hc : ∀ c, b ≠ .compare c) (hl : b ≠ .logical) (h : b.defined σ = false)
    (τ : Ty) : report impl b σ τ = [.undefined] := by
  cases b with
  | compare c => exact absurd rfl (hc c)
  | logical => exact absurd rfl hl
  | _ => simp [report, h]

/-- **A comparison whose right operand is a mismatch is only that, whatever impls its left operand's
type has** (expressions.mismatch-first). -/
theorem mismatch_first (c : Cmp) {σ τ : Ty} (h : τ ≠ σ) : report impl (.compare c) σ τ = [.right] := by
  simp [report, h]

/-- **`&&` and `||` check each operand against `bool`**, so they never give E0317, and give two
errors when neither is one (expressions.logical-operands). -/
theorem logical_two {σ τ : Ty} : Report.undefined ∉ report impl .logical σ τ ∧
    (report impl .logical σ τ = [.left, .right] ↔ σ ≠ .bool ∧ τ ≠ .bool) := by
  by_cases h : σ = .bool <;> by_cases h' : τ = .bool <;> simp [report, h, h']

end

end Stilt.Coverage
