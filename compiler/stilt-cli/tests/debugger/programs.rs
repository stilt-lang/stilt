//! The programs that the debuggers stop in.

/// A program with a recursive function, whose locals a debugger shows at line 5, and a `main`
/// whose locals of each kind it shows at line 17: a computed `f64` among them, which lives in a
/// float register from its first use on line 16, and a record and an option, each held inline in a
/// local per word (facts.native-allocation), which shows a variant's tag by the variant's name.
pub(crate) const PROGRAM: &str = "fn fib(n: i64) -> i64 {
  if n < 2 { return n }
  let a = fib(n - 1)
  let b = fib(n - 2)
  a + b
}

fn main() / io {
  let name = \"fib\"
  let ratio = 1.5
  let big = true
  let r = fib(10)
  let half = r.to_f64() / 110.0
  let point = Point { x: r, y: 2 }
  let found = [r].get(0)
  print(\"{half}\")
  print(\"{name} {r} {ratio} {big} {half} {point.y} {found else 0}\")
}

type Point = { x: i64, y: i64 }
";

/// A program whose `offset` is small and not recursive, so that a build runs its body in
/// `main`: a debugger stops at line 4 in `main`'s code, on the line of `offset`'s source, and
/// shows `offset`'s locals there, since lowering gives each local its name and the line table
/// maps the inlined code to its own lines (goals debug-speed and debuggable-builds). A record's
/// only field and a field that is a variant without a payload are shown as those of any record.
pub(crate) const INLINED: &str = "fn offset(x: i64) -> i64 {
  let doubled = Count { n: x * 2 }
  let end = End { at: doubled, side: Right }
  end.at.n + 1
}

fn main() / io {
  let a = offset(20)
  let b = offset(a)
  print(\"{a} {b}\")
}

type Count = { n: i64 }
type End = { at: Count, side: Side }
type Side = Left | Right
";

/// A program whose generic `pick` is compiled for the layout of a `Point`, two words: a debugger
/// stops at line 3 in that instance and shows its local of the type parameter by the positions
/// of its words (goal inline-values).
pub(crate) const GENERIC: &str = "fn pick<T>(first: bool, a: T, b: T) -> T {
  let chosen = if first { a } else { b }
  chosen
}

fn main() / io {
  let p = pick(false, Point { x: 1, y: 2 }, Point { x: 3, y: 4 })
  print(\"{p.x}\")
}

type Point = { x: i64, y: i64 }
";

/// A program whose arrays are held in memory, one local each (generics.large-arrays): a debugger
/// stops at line 7 and shows an element of each, by its index, and an element's parts.
pub(crate) const ARRAYS: &str = "use std.array

fn main() / io {
  var big: array.Array<i64, 65536> = array.fill(3)
  big[65535] = 9
  let pairs: array.Array<(i64, bool), 10> = array.fill((4, true))
  print(\"{big[65535]} {pairs[2].0}\")
}
";
