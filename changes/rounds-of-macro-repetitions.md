kind: docs

The Reference says that a round of a macro's repetition takes at least one token. So `$( $($x: name)* )+` matches no empty group, and such a use is E0222, as the compiler reports it.
