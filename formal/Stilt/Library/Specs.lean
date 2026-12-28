import Stilt.Lexical.Specs
import Stilt.Ops

/-!
# Which specs apply to a type

A format spec's precision and kind choose how a value is printed: a float in fixed or in
scientific notation, an integer in another base. The calculus has one operation for each
(`Stilt.FormatSpec` gives its text). std.invalid-specs lists the specs that are E0325, and
`invalid_iff` proves the list complete and exact: they are those for which there is no operation
that takes the operand's type. The width, the fill and the alignment pad the text that comes of
it, for any type.
-/

namespace Stilt

namespace Library

open Lexical (Spec SpecKind)

def Ty.isFloat : Ty → Bool
  | .float _ => true
  | _ => false

def Ty.isInt : Ty → Bool
  | .int _ => true
  | _ => false

/-- **The specs that don't apply to an operand of type `τ`**, each an E0325 (std.invalid-specs): a
precision without a kind, or the kind `e`, on anything but a float; and `x`, `X`, `o` or `b` on
anything but an integer, or with a precision.

Missing from std.invalid-specs: that the operand's type is the one its whole body gives it. -/
def invalid (s : Spec) (τ : Ty) : Bool :=
  match s.kind with
  | none => s.precision.isSome && !Ty.isFloat τ
  | some .exponent => !Ty.isFloat τ
  | some _ => !Ty.isInt τ || s.precision.isSome

/-- The operation that a precision and a kind ask for. With neither, a value is shown as it is
without a spec. -/
inductive Asks : Spec → Op → Prop
  | shown {s : Spec} : s.precision = none → s.kind = none → Asks s .showValue
  | fixed {s : Spec} {p : Nat} {f : FloatTy} : s.precision = some p → s.kind = none →
      Asks s (.fixed f p)
  | scientific {s : Spec} {f : FloatTy} : s.kind = some .exponent →
      Asks s (.scientific f s.precision)
  | hex {s : Spec} {k : IntTy} : s.precision = none → s.kind = some .hex →
      Asks s (.inBase k 16 false)
  | upperHex {s : Spec} {k : IntTy} : s.precision = none → s.kind = some .upperHex →
      Asks s (.inBase k 16 true)
  | octal {s : Spec} {k : IntTy} : s.precision = none → s.kind = some .octal →
      Asks s (.inBase k 8 false)
  | binary {s : Spec} {k : IntTy} : s.precision = none → s.kind = some .binary →
      Asks s (.inBase k 2 false)

/-- **A spec is E0325 exactly when nothing prints its operand so**: no operation that its
precision and kind ask for takes a value of the operand's type. -/
theorem invalid_iff {s : Spec} {τ : Ty} :
    invalid s τ = true ↔ ¬ ∃ op, Asks s op ∧ Op.Sig op [τ] .str := by
  obtain ⟨al, w, p, k⟩ := s
  constructor
  · rintro h ⟨op, ha, hs⟩
    cases ha <;> cases hs <;> simp_all [invalid, Ty.isFloat, Ty.isInt]
  · intro h
    refine Classical.byContradiction fun hv => h ?_
    cases k with
    | none =>
      cases p with
      | none => exact ⟨_, .shown rfl rfl, .showValue⟩
      | some p => cases τ <;> first | exact ⟨_, .fixed rfl rfl, .fixed⟩ | exact absurd rfl hv
    | some k =>
      cases k <;> cases p <;> cases τ <;>
        first
        | exact absurd rfl hv
        | exact ⟨_, .scientific rfl, .scientific⟩
        | exact ⟨_, .hex rfl rfl, .inBase⟩
        | exact ⟨_, .upperHex rfl rfl, .inBase⟩
        | exact ⟨_, .octal rfl rfl, .inBase⟩
        | exact ⟨_, .binary rfl rfl, .inBase⟩

-- `{x:.2}` and `{x:e}` print a float and not an integer; `{n:x}` an integer and not a float.
example : invalid { precision := some 2 } (.float .f64) = false ∧
    invalid { precision := some 2 } (.int .i64) = true ∧
    invalid { kind := some .exponent } (.int .i64) = true ∧
    invalid { kind := some .hex } (.int .u8) = false ∧
    invalid { kind := some .hex } (.float .f32) = true := by decide
-- `{x:.3e}` has both. `{n:.2x}` has no meaning for any type.
example : invalid { precision := some 3, kind := some .exponent } (.float .f64) = false ∧
    invalid { precision := some 2, kind := some .hex } (.int .i64) = true := by decide
-- `{s:*^9}` pads a value of any type.
example : invalid { align := some (some '*', .center), width := some 9 } .str = false := by decide

end Library

end Stilt
