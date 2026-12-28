import Stilt.Edits.Needed
import Stilt.Edits.Keys

/-!
# Edits of a running program

What a program that runs, or a session of the REPL, keeps when its files are edited (chapter 19 of
the Reference).

* **Running code.** A run goes on through edits that keep the declarations its code relies on, and
  each of these conditions on an edit is needed (`Stilt.Edits.Sound`, `Stilt.Edits.Again`
  and `Stilt.Edits.Needed`).
* **Maps and heaps.** A map, a set and a heap rely on the answers of `Hash`, `Eq` and `Ord` that they
  were built with. An edit whose bodies none of these reaches leaves every lookup, and one that
  changes a hash loses a key (`Stilt.Edits.Keys`).
-/
