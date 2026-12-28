kind: fix

The report of a panic starts on a line of its own, even after `io.ewrite` left a line open on standard error, so it is always the last two lines there. So do the `error:` line of a raise that escapes `main` and the `fatal:` line of a stack overflow.
