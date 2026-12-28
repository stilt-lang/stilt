# Stilt in brief

Stilt is a small, statically typed language. It reads like Rust without references, lifetimes, `mut` or semicolons. Every value is plain data: assigning or passing one gives an independent copy, at no cost you need to think about.

## Declarations

```stilt
use std.collections
use std.io

const LIMIT: i64 = 10

pub type Point = { x: f64, y: f64 }

pub type Shape =
  | Empty
  | Circle(center: Point, radius: f64)

/// ex: area(Empty) == 0.0
pub fn area(shape: Shape) -> f64 {
  match shape {
    Empty => 0.0
    Circle(_, radius) if radius < 0.0 => 0.0
    Circle(_, radius) => 3.14 * radius * radius
  }
}

fn grow(inout total: i64, by: i64) { total += by }

fn largest<T: Ord>(xs: List<T>, default: T) -> T { xs.max() else default }

impl Point {
  pub fn origin() -> Point { Point { x: 0.0, y: 0.0 } }
  pub fn right(self, by: f64) -> Point { Point { ..self, x: self.x + by } }
}

fn main() / io {
  var total = 0
  grow(inout total, LIMIT)
  print("total {total}, half {total.to_f64() / 2.0:.2}")
}
```

- `let` binds, `var` binds a variable. Function signatures are written in full, locals are inferred. An empty `[]` or `Map.new()` whose type nothing else gives needs one: `let xs: List<str> = []`.
- The last expression of a block is its value. `if`, `match` and blocks are expressions. `return`, `break` and `continue` exist.
- An `inout` parameter writes back to the caller's variable, and the call marks it: `f(inout x)`. A method's `inout self` isn't marked: `xs.push(1)`.
- Types: `i64` (the default integer), `i8` to `u64`, `f64`, `f32`, `bool`, `str`, `()`, tuples `(A, B)` read with `.0`, `List<T>`, `Map<K, V>`, `Set<T>`, `Option<T>`, `Result<T, E>`, functions `fn(A) -> B`. There is no character type: `s.chars()` is a list of `str`.
- Nothing converts by itself: `n.to_f64()`, `x.to_i64()` (an `Option` when it can fail), `"{n}"`. `/` on integers truncates, and `rem_euclid` never is negative. Overflow panics.
- Records, variants, tuples and collections compare, order, hash and print by themselves.
- `///` documents. A line `/// ex: EXPR` in it is a test. `test "name" { assert a == b }` is one too.

## Control flow

- `for x in xs { }`, `for (k, v) in map { }`, `for i in 0..n { }` with `a..=b` to include the end, `while cond { }`, `loop { }`. A range is no value: use `List.generate(n, |i| i)`.
- `match` must cover every case and takes the first that fits. Patterns: literals, `_`, names, `A | B`, tuples, `Some(x)`, `[]`, `[x]`, `[first, ..rest]`, records `{ x, .. }`, and `if` guards. An arm whose body is an assignment needs a block: `None => { n = 0 }`.
- `if let Some(x) = opt { }`. `let Some(x) = opt else return 0` leaves when the pattern doesn't fit.
- `opt else value` gives the content of an `Option` or the value. The right side may also be `return …`, `raise …`, `continue` or a block.

## Strings and closures

- `"{expr}"` interpolates any value that prints, and `\{` writes a brace. Strings don't have `+`: write `"{a}{b}"` or `"".join(parts)`. Formats: `{x:.2}`, `{n:>5}`, `{n:0>5}`.
- `s.len()` and `s.slice(a, b)` count bytes, `s.char_count()` characters.
- `|x| x + 1`, `|(a, b)| a + b`, `|x| { …; y }`. A closure reads what it captures and can't change it: change a `var` in a `for`. `.name` alone is the closure `|r| r.name`, and `.0` is `|t| t.0`.

## Errors

```stilt
type ParseError = | NoNumber(text: str) | Negative(n: i64)

fn parse(text: str) -> i64 / raise<ParseError> {
  let n = text.trim().to_i64() else raise NoNumber(text)
  if n < 0 { raise Negative(n) }
  n
}

fn total(texts: List<str>) -> i64 / raise<ParseError> {
  var sum = 0
  for text in texts { sum += try parse(text) }
  sum
}

fn or_zero(text: str) -> i64 {
  try parse(text) catch {
    NoNumber(_) => 0
    Negative(n) => -n
  }
}

test "a bad number" { assert Result.of(|| try parse("x")) == Err(NoNumber("x")) }
```

- A function that can fail says so in its row, after `/`: `/ raise<E>`, `/ io` for input and output, `/ {io, raise<E>}` for both.
- Each expression that calls one needs one `try`: `try f(g(x)) + h(y)` covers all of it. The error passes to the caller unless a `catch` handles it.
- `xs[i]` and `m[k]` panic when nothing is there, and `xs.get(i)`, `m.get(k)` give an `Option`. A panic is a bug, and can't be caught.
- An error that leaves `main` prints and exits with status 1. `exit(2)` ends at once.

## Library

These need no `use`. Methods that change their value need a `var`.

- **List**: `len is_empty get first last push pop insert(i, x) remove_at(i) contains index_of slice(a, b) take skip concat extend reversed sorted sorted_by(key) sorted_desc_by(key) map filter filter_map flat_map fold(init, f) any all find count(p) zip enumerate(start) chunks windows min max min_by max_by distinct group_by(key) count_by(key) partition clear`, `List.repeat(x, n)`, `i64.sum(xs)`, `f64.sum(xs)`. Sort by several keys with a tuple: `xs.sorted_by(|p| (-p.score, p.name))`.
- **Map** (keeps insertion order): `m[k] = v len get get_or(k, d) contains insert remove entries keys values filter(|k, v| …) map_values`, `Map.new()`, `Map.from_entries(pairs)`. `Map.with_default(0)` makes `m[k] += 1` work on a new key.
- **Set**: `Set.new() Set.from_list(xs) insert remove contains len union intersection difference to_list`.
- **str**: `chars split(sep) split_once(sep) split_whitespace lines trim starts_with ends_with strip_prefix strip_suffix contains index_of replace repeat pad_start(n, fill) pad_end ascii_lower ascii_upper is_ascii_digit is_ascii_alpha to_i64 to_f64`, and `sep.join(parts)`.
- **Option**: `map is_some is_none unwrap ok_or(e)`. **Result**: `Ok`, `Err`, `Result.of(|| try f())`.
- **i64**, **f64**: `abs min max pow clamp`, `f64`: `sqrt floor ceil round`.
- `use std.io`: `io.read_lines()`, `io.read_all()`, `io.write(s)`. `print` and `eprint` need no `use`. `use std.cli`: `cli.args()` without the program's name, `cli.arg(0)`. `use std.fs`: `fs.read(path)`, `fs.read_lines(path)`, `fs.write(path, text)`, `fs.exists(path)`; they raise `io.IoError`.
- `use std.collections`: `collections.Deque` with `push_back`, `pop_front`; `collections.Heap` with `push`, `pop` for the smallest.

## Rules that surprise

- A value that isn't used is an error: write `let _ = f()`.
- There are no default or named arguments, no overloading, no classes, no `null`, no exceptions besides `raise`, no global variables.
- A line ends a statement. A long expression goes on after an operator at the end of a line, before a `.method()` at the start of the next, and inside brackets.
- No name hides another of the same function, and `const` names are in capitals.
- A module is a file, named after it. An item of another module is written with its module: `io.read_all()`.

<!-- properties -->
## Properties

`/// prop: |a: i64, b: i64| add(a, b) == add(b, a)` above a function tests a law on generated values. A failure reports the smallest counterexample. Give the function a law or two: they find what examples miss.
<!-- end -->

## How to work

Each check answers with a JSON verdict. The task ends when `done` is true. A diagnostic gives its place and often `fixes`, whose `new` text you can apply as it is.
<!-- holes -->
Write `?` for a part you don't know yet. The rest is still checked, and `show` on the function lists the hole's type, the names in scope and the library functions that fit. A diagnostic's `alternatives` list what could stand in the place of the error.
<!-- end -->

A small edit names a part by its address and hash: `solution.area/body#c014` is the body of `area`, and `solution.area#006e` the whole declaration. Diagnostics and `show` give the addresses. An edit whose hash is out of date is refused: read the part again.
