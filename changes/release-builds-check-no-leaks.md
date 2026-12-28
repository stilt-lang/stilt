kind: fix

A release build no longer looks for objects that were never freed when it ends, as the Reference says: it collected cycles, counted the objects, and could print `stilt: internal error: N objects were never freed`. A debug build still checks.
