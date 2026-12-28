kind: fix

`extern fn SDL_Init(…)` no longer offers to rename the function, which would then name no function of C: the error says that a C function named in upper case is called through one of C with a lower-case name. The fix that renames a function of your own keeps a run of capitals as one word, so `parseHTTPBody` becomes `parse_http_body`.
