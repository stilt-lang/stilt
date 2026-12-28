import Stilt.Run.Checks
import Stilt.Check.DeclsProgram
import Stilt.Check.Expr

/-!
# Checking that a program is accepted

`Program.check` derives `Program.Accepted` of a program, or gives the reason why it doesn't: the
checker of declarations and that of bodies build the typing derivation, and the other checks are
computations (`Program.failedChecks`). So `soundness` holds of a program that the check takes
(`Program.promises_of_check`), and `stilt-model` runs it on each program that the reference
interpreter exports.

A reason is no proof that the program isn't accepted (`Program.underived`): neither checker is
proved to find each derivation, and the model's analysis of facts is a part of the Reference's. It
knows nothing of an array's size, of a map's default, nor of what a function value's type limits.
-/

namespace Stilt

open scoped Check
open Check

/-- Checks everything that `Program.Accepted` asks of a program. The limits come before the other
checks for their reason, which names the function. -/
def Program.check (p : Program) : Checked p.Accepted := do
  let ⟨typed⟩ ← p.checkWith exprChecker
  let _ ← limitsKept p
  let ⟨passes⟩ ← Checked.of (p.failedChecks = []) fun _ =>
    s!"it fails the checks {", ".intercalate p.failedChecks}"
  return ⟨typed.accepted passes⟩

/-- A program that the check takes is accepted. -/
theorem Program.accepted_of_check {p : Program} (h : p.check.toBool = true) : p.Accepted :=
  Checked.holds h

/-- A program that the check takes keeps every promise of `soundness`, in each of its runs. -/
theorem Program.promises_of_check {p : Program} (h : p.check.toBool = true) (fuel : Nat)
    (input : String) : p.Promises fuel input :=
  soundness p fuel input (Program.accepted_of_check h)

/-- Why the model doesn't derive that `p` is accepted, when it doesn't. -/
def Program.underived (p : Program) : Option Reason :=
  match p.check with
  | .ok _ => none
  | .error why => some why

/-- A program of which there is nothing to say is accepted. -/
theorem Program.accepted_of_underived {p : Program} (h : p.underived = none) : p.Accepted := by
  unfold Program.underived at h
  split at h
  · rename_i a _; exact a.down
  · exact absurd h (by simp)

end Stilt
