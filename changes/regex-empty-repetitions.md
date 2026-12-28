kind: fix

`std.regex` finds the match that the Reference gives for a pattern that repeats a part which may match nothing. A repetition that matched nothing ends its quantifier, so `(|a)*` matches nothing at the start of `aa`, where it matched the whole text. In `(a*)*` or `(a|b*)*`, a group holds what the last repetition matched, which may be nothing ([std.regex-matching](../reference/17-std.md#std.regex-matching)). A pattern whose repeated parts each match something matches as before.

A class finds its range by halves, so that a class of many ranges is faster. The Reference now says that `(?:…)` adds nothing to a pattern's size, that `escape` of more than 100,000 characters gives a pattern that is `TooLarge`, and what the time of a search grows with ([std.regex](../reference/17-std.md#std.regex), [std.regex-syntax](../reference/17-std.md#std.regex-syntax), [std.regex-replacing](../reference/17-std.md#std.regex-replacing)).
