import Stilt.Programs.DocLines
import Stilt.Programs.Running
import Stilt.Programs.ErrorPlaces
import Stilt.Programs.ManifestPlaces
import Stilt.Programs.Results
import Stilt.Programs.Duplicates
import Stilt.Programs.Signatures

/-!
# Programs, from their files to what their commands report

What chapters 4 and 19 of the Reference say of a program as a whole. `Stilt.Names` has its names,
its packages and their versions, and `Stilt.Recovery` what a program with errors reports.

* **Docs.** Every doc comment of a file that parses documents a declaration, and which of its lines
  are examples and properties (`Stilt.Programs.DocLines`).
* **Runs.** What `run` prints of a program with errors, and what it leaves when they are corrected
  (`Stilt.Programs.Running`). A `check-error` panic says which body had the error
  (`Stilt.Programs.ErrorPlaces`).
* **Tests.** The results of `stilt test`, one for each test, example and property, in one order
  (`Stilt.Programs.Results`).
* **Manifests.** A manifest has no error exactly when the toolchain can read it
  (`Stilt.Programs.Manifest`), and each error is at a key that it holds
  (`Stilt.Programs.ManifestPlaces`).
* **Docs pinned to signatures.** A signature's text changes exactly when something other than docs
  and bodies does (`Stilt.Programs.Signatures`).
* **Duplicate bodies.** What the size of a body counts (`Stilt.Programs.BodySize`), and which bodies
  of a program are reported, each with the first that is the same (`Stilt.Programs.Duplicates`).
-/
