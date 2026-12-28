import Stilt.Recovery.Clean
import Stilt.Recovery.Mutations
import Stilt.Recovery.Facts
import Stilt.Recovery.Lacking
import Stilt.Recovery.Order
import Stilt.Recovery.OneForEach
import Stilt.Recovery.Blocks
import Stilt.Recovery.Reached
import Stilt.Recovery.Generated
import Stilt.Recovery.Depth
import Stilt.Recovery.Chains
import Stilt.Recovery.Exact
import Stilt.Recovery.EditExamples
import Stilt.Recovery.Canonical
import Stilt.Recovery.Session
import Stilt.Recovery.Suite
import Stilt.Recovery.Quoted
import Stilt.Recovery.Property
import Stilt.Recovery.DiagnosticPlaces
import Stilt.Recovery.BrokenItems
import Stilt.Recovery.AddressText

/-!
# Programs with errors, and the tools

What chapters 18 and 19 of the Reference promise, and the part of chapter 1 that says when a test
passes.

* **Programs with errors.** `Stilt.Recovery.Marking` checks a body that may have mistakes, and
  `Stilt.Recovery.Report` chooses what it reports. No diagnostic arises from the error type
  (`Stilt.Recovery.Blurring`), a body without errors never meets it (`Stilt.Recovery.Clean`), and
  mistakes of phase 1 in different bodies give one diagnostic each, for the class of mistakes that
  `Stilt.Recovery.TotalRecovery` states. A bracket left out breaks one part of a file
  (`Stilt.Recovery.OneForEach`), or one member of a trait or an impl (`Stilt.Recovery.Blocks`). A
  run that reaches no body with an error is that of the corrected program, and one that reaches one
  panics there, once it has written what the corrected program writes before
  (`Stilt.Recovery.Reached`).
* **Properties.** A case is made from its number alone, with values of the parameters' types
  (`Stilt.Recovery.Generated`). Shrinking ends, on values that fail as the case did
  (`Stilt.Recovery.Shrink`, `Stilt.Recovery.Chains`). A property that checks gives a verdict on each
  case, and changes nothing outside itself (`Stilt.Recovery.Property`).
* **Edits.** The text of an address is that of no other one, whatever a test's name holds
  (`Stilt.Recovery.AddressText`). An address names one part or the edit is refused, an edit that
  applies was made for the text that the part has, up to a collision of its hash, and edits of
  different parts commute (`Stilt.Recovery.Resolve`, `Stilt.Recovery.Edits`). A diagnostic is given
  the smallest part that holds it (`Stilt.Recovery.DiagnosticPlaces`), and a declaration that
  doesn't parse is replaced as a whole (`Stilt.Recovery.BrokenItems`).
* **The REPL.** Every binding that a session holds has its type, after any inputs and any edits of
  the program (`Stilt.Recovery.Session`). A value that holds functions keeps it because an edit
  that changes a signature drops it, and an edit of one signature shows that it must
  (`Stilt.Recovery.Kept`).
* **Conformance.** A test passes when its entries are the diagnostics reported, each as many times
  (`Stilt.Recovery.Suite`).

The checker of this directory is one of its own, of a small language with mistakes. It is not
proved to accept what the typing of `Stilt.Typing` accepts.
-/
