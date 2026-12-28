kind: docs

The Reference says which limit a macro's use passes when its expansions would pass both: they expand in the order of the source, so `deep!() + large!()` is E0224 and `large!() + deep!()` is E0231. The compiler reports what it did before.
