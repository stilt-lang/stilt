import Stilt.Edits.Needed
import Stilt.Edits.Keys
import Stilt.Edits.NewText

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
* **The text of an edit.** An edit's text is one instance of the part it replaces, and then the file with
  the text in place has one tree, the old one with that part's tree replaced (`Stilt.Edits.NewText`).
-/
