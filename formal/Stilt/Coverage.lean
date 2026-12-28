import Stilt.Coverage.Complete
import Stilt.Coverage.Cost
import Stilt.Coverage.Repeated
import Stilt.Coverage.Examples
import Stilt.Coverage.Always
import Stilt.Coverage.Bytes
import Stilt.Coverage.Bound
import Stilt.Coverage.Irrefutable
import Stilt.Coverage.WrittenExamples
import Stilt.Coverage.FieldPatterns
import Stilt.Coverage.Bits
import Stilt.Coverage.FloatText
import Stilt.Coverage.Operands

/-!
# Patterns and numbers

What chapters 6 and 9 of the Reference say beyond the calculus, with the rules of chapter 8 on the
operands of an operator.

- `Stilt.Coverage.Algorithm` is the algorithm that decides whether a `match` covers its type and which
  arms can never match. `Arms` proves its answers right both ways, `Message` that the missing pattern
  it shows is one of the type, `Ends` that it always answers, `Cost` that its calls can double with
  each column, `Repeated` that a row that comes again changes nothing, and `Complete` that the
  calculus's rule accepts every exhaustive `match`.
- `Binding` and `Bound` prove which part of a value each name of a pattern stands for, and
  `Irrefutable` that an irrefutable pattern matches every value.
- `Written` reads the bare names of a pattern against the type it is matched against, and proves that
  it finds the variants that fit, `Positions` decides where a pattern must be irrefutable and what an
  `else` after one means, and `FieldPatterns` which patterns match a record without its name.
- `Integers` and `Bits` give the results of the integer operators and when each panics, `Decimal` the
  text of integers, and `Shortest` and `FloatText` the text of floats.
- `Operands` gives the errors of an operator's operands.
-/
