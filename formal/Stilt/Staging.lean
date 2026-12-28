import Stilt.Staging.Uses
import Stilt.Staging.Order
import Stilt.Staging.Parts
import Stilt.Staging.SmallGrammar
import Stilt.Staging.BlindRuns
import Stilt.Staging.Erasure
import Stilt.Staging.FoldTyped
import Stilt.Staging.FoldExamples
import Stilt.Staging.FillExamples
import Stilt.Staging.MetaExamples
import Stilt.Staging.Whole
import Stilt.Staging.Fields
import Stilt.Staging.Arms
import Stilt.Staging.ReflectExamples
import Stilt.Staging.WalkEnds
import Stilt.Staging.ExactImpls

/-!
# Macros, staging and reflection

The model of chapter 16 of the Reference, over the expressions and types of the main calculus.

* **Pattern macros**: `Tokens` to `Uses` match a macro's patterns, one arm and one way, and fill
  its template, and `Expansion` ends nested expansions, in every order. `Order` gives the
  one error of an expansion that fails.
* **Filling**: `Fill`, `FillFree` and `FillTyped` replace the holes of a template or a quote with
  code, hygienically, and keep its type.
* **Procedural macros**: `Meta` runs a macro's body within its steps and frames; `MetaTyped`
  proves that it never goes wrong and `MetaEnds` that it always ends, one way.
* **Staging**: `Static` says what is known at build time, `Folding` replaces a staged form with
  what it leaves, `Erasure` proves that the program does the same and `FoldTyped` that it keeps
  its type.
* **Reflection**: `Shapes`, `Made`, `Collections` and `Fields` are what a type's shape reads and
  builds, `Walk` the check of the types it holds, which ends on every type (`WalkEnds`), `Derive` a
  function over shapes, and `Arms` the typing of an arm and of a bound test. `TypeFold`, `TypeHeads`
  and `TypeWalk` write the types and declarations of the calculus as those of the growth test, and
  `TypeWalkEnds` proves that the check ends on each of them. `ExactWalk` and `ExactImpls` are a rule
  on types that grow that refuses only a walk without end.

`Whole` puts a macro's code into a `Stilt.Program`, and says what is assumed between the source
and the calculus.
-/
