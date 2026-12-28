kind: fix

Starting a program that is found and may be executed, but that the system can't run, raises `Other(program)`. A script whose first line names a missing interpreter raised `NotFound(program)`, and one whose interpreter may not be executed raised `PermissionDenied(program)`, so a program took a script that is there for one that isn't. A command whose working directory can't be entered raised `PermissionDenied(program)` too, and raises `Other(program)`. [std.process-starting](../reference/17-std.md#std.process-starting) keeps `NotFound` for a program that isn't found:

```stilt
let ran = try "{process.run("./report", []).status}" catch e because "it shows the error" => "{e}"
```

When `./report` is an executable file that starts with `#!/usr/bin/python2`, on a machine without it, `ran` was `NotFound("./report")`, and is now `Other("./report")`.
