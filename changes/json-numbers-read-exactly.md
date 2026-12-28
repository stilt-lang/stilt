kind: fix

`json.from_text` and `json.from_value` read an `f32` as the number that the text writes, rounded once. They rounded it to an `f64` first, so that a few numbers read as the `f32` beside theirs, and `7.038531e-26` didn't come back from its own JSON. `-0` now reads as 0 for every integer type, as other languages write it for a zero ([std.json-reading](../reference/17-std.md#std.json-reading)).

In a static expression, `to_f32` of an integer and of a text round once too, as they do at run time. There, a text beyond the largest `f32` gives `None`, and so does `"1."` ([meta.static-expressions](../reference/16-meta.md#meta.static-expressions), [numbers.conversions](../reference/06-numbers.md#numbers.conversions), [numbers.parsing](../reference/06-numbers.md#numbers.parsing)).
