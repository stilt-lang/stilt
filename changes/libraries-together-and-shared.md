kind: tools
rfc: 0004

A C program can now link several Stilt libraries: every name a library defines but its exported functions' carries a prefix of its own. `stilt build --lib --shared` writes a shared library, `libNAME.dylib` on macOS and `libNAME.so` on Linux, which exports only the exported functions, so a fix reaches a C program by replacing the file.
