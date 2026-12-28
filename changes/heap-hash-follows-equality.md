kind: fix

Two equal heaps have equal hashes, whatever their elements' `Ord` compares. Before, with an `Ord` that reads only some fields, two heaps could be `==` and hash differently, so a `Map` with heaps as keys didn't find an equal one. The hash of a `Heap` now depends on its length alone.
