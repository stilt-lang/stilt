kind: tools

`stilt show --release` says what each function allocates in the release build, by kind and line: values of recursive types, closures, lists, strings, the appends and stores that may take more memory, the writes that copy a shared value, and the calls of native functions that allocate.
