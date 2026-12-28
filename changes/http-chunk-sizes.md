kind: fix

`std.http` reads a chunk whose size has more than 15 digits, as `0000000000000005`. It took the message for one that isn't HTTP/1.1.
