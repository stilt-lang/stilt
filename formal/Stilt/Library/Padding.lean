import Stilt.Lexical.Specs
import Stilt.Ops

/-!
# How a format spec pads

A width, a fill and an alignment pad the shown text of a value of any type. `padText_spec` says
what they give, and `padding` what stands for a fill or an alignment that the spec leaves out. The
alignment goes by the type that the splice has where it is written, so it is chosen before a
generic function is instantiated.
-/

namespace Stilt

namespace Library

open Lexical (Spec)

/-- **A padded text is the text among copies of the fill**, as long as the width or as the text,
whichever is longer, both counted in Unicode scalar values. The copies are all after it, all
before it, or as many on each side, with the odd one after (std.width-fill-and-alignment). -/
theorem padText_spec (fill : Char) (align : Align) (width : Nat) (s : String) :
    (padText fill align width s).length = max s.length width ∧
      ∃ l r, padText fill align width s = String.ofList (List.replicate l fill) ++ s ++
          String.ofList (List.replicate r fill) ∧
        match align with
        | .left => l = 0
        | .right => r = 0
        | .center => r = l ∨ r = l + 1 := by
  cases align with
  | left =>
    refine ⟨?_, 0, width - s.length, by simp [padText], rfl⟩
    simp [padText]; omega
  | right =>
    refine ⟨?_, width - s.length, 0, by simp [padText], rfl⟩
    simp [padText]; omega
  | center =>
    refine ⟨?_, (width - s.length) / 2, (width - s.length) - (width - s.length) / 2, rfl, ?_⟩
    · simp [padText]; omega
    · show _ ∨ _; omega

/-- Whether a type is a numeric one. A type parameter isn't. -/
def Ty.isNumeric : Ty → Bool
  | .int _ | .float _ => true
  | _ => false

def side : Lexical.Align → Align
  | .left => .left
  | .center => .center
  | .right => .right

/-- **The operation that pads a splice of type `τ`**, as it is written: the fill is a space unless
the spec gives one, and without an alignment a numeric type aligns right and any other left
(std.width-fill-and-alignment). -/
def padding (s : Spec) (τ : Ty) : Op :=
  match s.align with
  | some (fill, a) => .pad (fill.getD ' ') (side a) (s.width.getD 0)
  | none => .pad ' ' (if Ty.isNumeric τ then .right else .left) (s.width.getD 0)

-- `{n:4}` aligns right and `{s:4}` left.
example : padding { width := some 4 } (.int .i64) = .pad ' ' .right 4 ∧
    padding { width := some 4 } .str = .pad ' ' .left 4 := by decide
-- `{x:4}`, with `x: T`, aligns left. At `T = i64`, `{x:4}` written on an `i64` aligns right, so the
-- operation can't be chosen from the type that instantiates `T`.
example (T : Name) : padding { width := some 4 } (.param T) = .pad ' ' .left 4 := rfl
-- `{7:*^4}` gives `*7**`.
example : padding { align := some (some '*', .center), width := some 4 } (.int .i64) =
    .pad '*' .center 4 ∧ padText '*' .center 4 "7" = "*7**" := by decide

end Library

end Stilt
