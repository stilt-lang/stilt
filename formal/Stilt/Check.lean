import Stilt.Check.DeclsAccepted
import Stilt.Check.DeclsExamples
import Stilt.Check.DeclsFolds
import Stilt.Check.ExprExamples

/-!
# Checking programs

`Program.WellTyped` as a check that gives a proof: `Stilt.Check.Expr` types bodies, and
`Stilt.Check.Decls` everything around them. `Program.checkWith` joins the two, and `Program.check`
(`Stilt.Check.DeclsAccepted`) adds the other checks of `Program.Accepted`, which are computations.
-/
