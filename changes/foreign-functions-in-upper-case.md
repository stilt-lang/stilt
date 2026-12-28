kind: fix

The fix of `extern fn SDL_Init(…)` renames the function `sdl_init` and keeps its C symbol, `= "SDL_Init"`: with the name alone, it would name no function of C. The fix that renames a function of your own keeps a run of capitals as one word, so `parseHTTPBody` becomes `parse_http_body`.
