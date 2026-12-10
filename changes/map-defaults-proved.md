kind: language
rfc: 0002

Under `without panic`, `m[k]` is now proved when the body declares `m` with `Map.with_default(d)` and never assigns it again or passes it `inout`, so `var counts = Map.with_default(0)` followed by `counts[w] += 1` needs no rewrite. `stilt show` prints `proved missing-key by a default`.
