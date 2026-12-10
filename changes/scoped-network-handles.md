kind: library
rfc: 0003

`net.with_connection`, `net.with_listener` and `net.with_socket` open a handle, give it to a callback, and close it however the callback ends: by returning, by a raise passing through, or by a handler ending the call.
