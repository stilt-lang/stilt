kind: tools

A release build for x86-64 compiles its C at `-O2`, as one for aarch64 does, where it compiled at `-O1` to avoid a pass of clang that stalls on some large functions. That pass alone is now left out.
