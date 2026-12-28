kind: fix

`std.http` refuses to write a method, a target or a header that would be read as something else. A `\r`, a `\n` or a `\0` in one of them raises `Message`, and nothing is sent. So does a method or a target that is empty or holds a space, and a header's name that is empty, holds a `:` or has whitespace at an end ([std.http-messages](../reference/17-std.md#std.http-messages)).

Such a text was written as it is, so one taken from a form or a URL could add a header, or a second request that the program never made. By [std.http](../reference/17-std.md#std.http), `std.http` speaks HTTP/1.1 as RFC 9112 writes it, so that was a fault. A program for which the change shows:

```stilt
let request = http.Request.new("GET", "/").with_header("X-Name", "Ada\r\nX-Admin: yes")
try http.write_request(inout conn, request)
```

This sent two headers, and now raises `Message("header")`. `http.send`, `http.get` and `http.post` raise it too. `http.serve_one` raises it for a response of its `handle`, and `http.serve` closes that connection with no answer and goes on.
