kind: tools

In a release build, a loop that copies the same list in each turn before it writes the copy, as `ys = xs` then `ys[0] = 1` does, reuses the memory of the last turn's copy instead of freeing it and allocating as much again.
