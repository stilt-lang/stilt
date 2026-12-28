import Stilt.Inference.MatchExamples
import Stilt.Inference.OptionExamples
import Stilt.Inference.ValueExamples

/-!
# Inference of types

The types of a body are inferred within it (types.inferred-per-body), by unification.

- `Inference.Shape`, `.Store` and `.Unify`: what is known of the types that a body leaves open, and
  how two types are made one. `unify_spec` says that this loses nothing.
- `Inference.Terms`, `.Fields`, `.Patterns` and `.Infer`: bodies as they are written, and their
  inference in evaluation order, each expression checked against its expected type, and each pattern
  against the type of what it matches.
- `Inference.Sound`, `.Cases`, `.PatternTypes`, `.Reads` and `.Typed`: what inference gives is typed
  by the rules of the calculus.
- `Inference.Typings`, `.Steps`, `.Complete`, `.CompleteCases`, `.CompletePatterns` and
  `.Principal`: the typings of a body, without an order or unknowns, are all instances of what
  inference gives.
- `Inference.Strict`, `.Undecided` and `.Answers`: the defaults of literals, the types that a body
  leaves undecided, and what these say of the answer for a whole body.
- `Inference.Options`: what reads through an `Option`, key paths, and a dot after a hole.
- `Inference.Examples`, `.MatchExamples`, `.OptionExamples` and `.ValueExamples`: the examples of the
  Reference, matches and record literals, and the arguments of value parameters.
-/
