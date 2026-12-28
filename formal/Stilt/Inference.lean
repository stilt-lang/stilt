import Stilt.Inference.OptionExamples

/-!
# Inference of types

The types of a body are inferred within it (types.inferred-per-body), by unification.

- `Inference.Shape`, `.Store` and `.Unify`: what is known of the types that a body leaves open, and
  how two types are made one. `unify_spec` says that this loses nothing.
- `Inference.Terms`, `.Fields` and `.Infer`: bodies as they are written, and their inference in
  evaluation order, each expression checked against its expected type.
- `Inference.Sound`, `.Cases`, `.Reads` and `.Typed`: what inference gives is typed by the rules of
  the calculus.
- `Inference.Typings`, `.Steps`, `.Complete`, `.CompleteCases` and `.Principal`: the typings of a
  body, without an order or unknowns, are all instances of what inference gives.
- `Inference.Strict`, `.Undecided` and `.Answers`: the defaults of literals, the types that a body
  leaves undecided, and what these say of the answer for a whole body.
- `Inference.Options`: what reads through an `Option`, key paths, and a dot after a hole.
- `Inference.Examples` and `.OptionExamples`: the examples of the Reference.
-/
