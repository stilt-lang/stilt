import Stilt.Counts.Examples
import Stilt.Counts.Leaks
import Stilt.Counts.Walk

/-!
# Reference counts

A run over a heap whose objects count the references to them, and that it gives what the run over
values gives.

- `Reach`, `Right`, `Leaks`: what a program reaches, what makes the counts right, and what a release
  does to them. It frees an object once, and only when nothing that the program holds reaches it. It
  leaves only what a cycle that nothing reaches leads to.
- `Suspects`, `Walk`, `Collect`: the collection of cycles, from the candidates that releases leave
  behind. It frees every object that nothing reaches, and no other.
- `Values`, `Memory`, `Objects`, `Writes`: what the words of a heap mean, and each operation of a
  build: copies, releases, new objects, `when`s, and writes, in place or in a copy.
- `Machine`, `Registers`, `Steps`, `Runs`: programs of registers and calls, run over values and over
  the heap. Both show the same, whenever cycles are collected, and none meets a fault.
- `Examples`: programs, and builds that break a rule.

Left out: the runtime computes a collection's sets in place, with a color for each object. It
doesn't look into the object of a `Shared` whose value a `when` holds, and collects only while no
other thread runs the program. The machine's programs aren't those of the calculus
(`Stilt.Syntax`), whose runs share storage without counts (`Stilt.Sharing`).
-/
