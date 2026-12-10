kind: tools

A release build now runs a chain such as `xs.map(f).filter(g)` as one loop, without making the list between the steps, where nothing the program does can tell: neither step performs an effect, and at most one can panic. `stilt show --release` lists the loops it fuses. The pipeline benchmark runs about a sixth faster and its peak memory falls by a third.
