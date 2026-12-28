import Stilt.Check.Decls

/-!
# Checking programs

`Program.checkWith` builds `Program.WellTyped` of a program, from a checker of bodies: its
declarations are well formed, no non-escaping parameter escapes, each function's body fits its
signature, and `main`'s fits `()` and its row.
-/

namespace Stilt

open scoped Check
open Check

instance (D : Decls) (d : FnDecl) : Decidable (d.NoEscape D) := by
  unfold FnDecl.NoEscape; infer_instance

/-- Checks that a program is well typed, its bodies with `checker`. -/
def Program.checkWith (checker : (D : Decls) → BodyChecker D) (p : Program) :
    Checked p.WellTyped := do
  let check := checker p.decls
  let ⟨decls⟩ ← Checked.within "the declarations" (wellFormed check)
  let ⟨noEscape⟩ ← Checked.each (fun d : FnDecl => d.NoEscape p.decls)
    (fun d => s!"a non-escaping parameter of {d.name} escapes") p.decls.fns
  let ⟨closed⟩ ← Checked.of (Ty.fn [] .unit p.row).Closed fun _ => "main's row names a row variable"
  let ⟨unhandled⟩ ← Checked.of (p.row.effects = [] ∧ p.row.resume = none)
    fun _ => "main's row holds an effect that nothing handles"
  let ⟨fns⟩ ← Checked.all (P := fun d => d.WellTyped p.decls d.scope)
    (fun d => Checked.within d.name (check.fn d)) p.decls.fns
  let ⟨main⟩ ← Checked.within "main" (check.main p.main p.row)
  return ⟨Program.TypedIn.wellTyped ⟨decls, fns, closed, unhandled, main⟩ noEscape⟩

/-- A program that the check takes is well typed. -/
theorem Program.wellTyped_of_checkWith {checker : (D : Decls) → BodyChecker D} {p : Program}
    (h : (p.checkWith checker).toBool = true) : p.WellTyped := Checked.holds h

end Stilt
