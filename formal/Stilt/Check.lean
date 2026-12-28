import Stilt.Check.DeclsExamples
import Stilt.Check.ExprEq
import Stilt.Check.ExprOps
import Stilt.Check.ExprShapes
import Stilt.Check.ExprTraits

/-!
# Checking programs

`Program.WellTyped` as a check that gives a proof: `Stilt.Check.Expr` types bodies, and
`Stilt.Check.Decls` everything around them. `Program.checkWith` joins the two, and
`Stilt.Run.Checks` adds the other checks of `Program.Accepted`.
-/
