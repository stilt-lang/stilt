kind: library
rfc: 0003

`stream.closing(f)` calls `f` with a stream that is already open, as one that `accept` gave, and closes it however `f` ends: by returning, by a raise passing through, or by a handler ending the call. `http.serve_one` and `http.serve` use it, so a `handle` that raises no longer leaves its connection open.
