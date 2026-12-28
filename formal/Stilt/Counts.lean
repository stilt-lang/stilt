import Stilt.Counts.Examples
import Stilt.Counts.Headers.Examples
import Stilt.Counts.Leaks
import Stilt.Counts.OwnedExamples
import Stilt.Counts.Translate.PartsExamples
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
- `Alone`, `Own`, `Kept`, `Owned`, `Claimed`, `InPlace`: which registers hold storage of their own.
  A claim of it that is right for each instruction holds at every step, a write to such a register
  copies nothing, and a function limited so makes no object.
- `Pointers`, `Headers`: the headers of lists that a release build keeps in C variables, and the
  writes through a pointer into a value of several words, after which it must give them up.
- `Translate`: from the calculus (`Stilt.Syntax`) to the machine. A program of a first-order part of
  it prints, over the heap, what the evaluator with copies says, whether it ends with a value or
  with a panic, which is then of the same kind.

**Only a part of the calculus is translated.** `compile` (`Translate/Code.lean`) checks the types of
what it translates, and lists what it refuses, such as closures, handlers, strings and `for`. For a
program that doesn't end, nothing is proved.
The examples of `Shared`, cycles and headers are programs written by hand for the machine. The
translation is the model's own: neither implementation's compiler is proved here.

Of what a release build does, this covers the counts, the writes in place, a value built in the
memory of one that is consumed, and the headers kept in variables. It doesn't cover:

- parameters that are borrowed, which a call passes without counting a reference;
- the use of a freed object's memory for a new one: an address is never used twice here, so what is
  proved is that a run never touches an object once it is freed;
- the memory of the last list, kept for the next copy (`compiler/stilt-codegen-c/src/spares.rs`);
- fusion and the tests hoisted out of loops, which `Stilt.Builds` proves over a language of its own,
  where no pointer leads into a value.

The runtime computes a collection's sets in place, with a color for each object. It doesn't look
into the object of a `Shared` whose value a `when` holds, and collects only while no other thread
runs the program.
-/
