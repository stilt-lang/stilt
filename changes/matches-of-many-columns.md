kind: fix

The time of `stilt check` no longer doubles with each column of a `match` on a tuple or a record whose arms each test one or two of them. With 17 columns it was half a second, and with 24 it took over 20 seconds.
