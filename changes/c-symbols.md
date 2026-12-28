kind: language
rfc: 0009

A foreign function can give its C symbol after `=`, as in `extern fn sdl_init(flags: u32) -> i32 = "SDL_Init"`, so a program can call C functions named in upper case. A string that no C function has as its name is E0354, and so are two declarations of one symbol in a package whose types disagree.
