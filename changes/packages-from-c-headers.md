kind: tools
rfc: 0009

`stilt new PATH --header FILE` starts a library package that declares what a C header declares: its functions, the structs they use, and its enumerations and integer macros as constants. A comment at the end of the module lists what it leaves out, each with its reason. `--link NAME` adds a C library to the manifest's `link`.
