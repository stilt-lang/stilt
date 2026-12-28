kind: fix

An invalid escape in the head of a trait, as in `trait Swap "\q" {`, reports that error alone. Each method of an impl of the trait was also reported as no member of it, E0306.
