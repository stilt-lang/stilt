kind: fix

Two writes that copy are no longer reported as made in place. After `let c = o`, `let d = o`, `o = [7]` and `o = c`, `o` holds its first value again, which `d` still reads, so `o[0] = 9` copies. After `var y = o`, `let c = o` and `let z = c`, `y[0] = 9` copies when `z` is read after it. `stilt show` now marks these writes `copy`, and `without copy` rejects them with E0204. What the programs print doesn't change. This corrects a fault, against the paragraphs `modes.shared-self-parts` and `modes.shared-holders`, so a function `without copy` that checked before may not check now.
