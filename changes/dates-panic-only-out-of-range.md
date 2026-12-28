kind: fix

`DateTime.since` panics only when the duration doesn't fit in an `i64` of nanoseconds. It panicked for some durations that fit, of about 292 years. `unix_seconds` and `unix_ms` likewise give every count that fits, down to the first `i64` ([std.date-times](../reference/17-std.md#std.date-times)). The Reference now names the panic of each method of `DateTime`: `unix_seconds`, `unix_ms`, `weekday`, `plus` and `since` panic with `overflow`.
