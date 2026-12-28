kind: fix

A WebAssembly module whose standard output is closed, as `head` closes it once it has read enough, now ends with status 1, where a native build ends with 141. It went on forever.
