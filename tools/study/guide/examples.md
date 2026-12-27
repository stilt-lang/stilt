# Two complete examples

A module, with its tests:

```stilt
/// A shift of a worker, from its first hour up to its last, which it leaves out.
pub type Shift = { worker: str, from: i64, to: i64 }

/// The hours of each worker, the busiest first. Raises the name of a worker whose shift ends
/// before it starts.
pub fn hours(shifts: List<Shift>) -> List<(str, i64)> / raise<str> {
  var totals = Map.with_default(0)
  for { worker, from, to } in shifts {
    if to < from { raise worker }
    totals[worker] += to - from
  }
  totals.entries().sorted_by(|(worker, total)| (-total, worker))
}

test "adds the shifts of a worker" {
  let shifts = [Shift { worker: "Ida", from: 9, to: 12 }, Shift { worker: "Ida", from: 13, to: 17 }]
  assert Result.of(|| try hours(shifts)) == Ok([("Ida", 7)])
}
```

A program, which numbers the lines of a file:

```stilt
use std.cli
use std.fs
use std.io

fn main() / io {
  let path = cli.arg(0) else {
    eprint("usage: number FILE")
    exit(2)
  }
  match Result.of(|| try fs.read_lines(path)) {
    Ok(lines) => for (n, line) in lines.enumerate(1) { print("{n:>3} {line}") }
    Err(io.NotFound(_)) => {
      eprint("no file {path}")
      exit(1)
    }
    Err(error) => {
      eprint("{error}")
      exit(1)
    }
  }
}
```
