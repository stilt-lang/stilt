# Compile-time code in brief

Stilt has three kinds of code that work on types and on source rather than on values.

## Reflection

A generic function reads the fields or the variants of any type through `T.shape()`:

```stilt
use std.meta

type Pet = { name: str, age: i64 }
type State = | Idle | Busy(task: str)

/// Any value as text.
fn describe<T>(value: T) -> str {
  comptime match T.shape() {
    Int(n) => n.text(value)
    Str(c) => c.get(value)
    Record(fields) => {
      var parts: List<str> = []
      comptime for f in fields { parts.push("{f.name()}={describe(f.get(value))}") }
      " ".join(parts)
    }
    Variants(cases) => {
      var name = ""
      comptime for c in cases { if c.get(value).is_some() { name = c.name() } }
      name
    }
    _ => T.name()
  }
}

/// A value of any record of numbers and texts, with every field zero or empty.
fn blank<T>() -> T / raise<str> {
  match T.shape() {
    Int(n) => n.parse("0") else raise "no zero"
    Str(c) => c.make("")
    Record(fields) => try fields.build(|f| try blank())
    _ => raise "no blank {T.name()}"
  }
}

fn same<T>(a: T, b: T) -> bool { if T: Eq { a == b } else { false } }

test "reflection" {
  assert describe(Pet { name: "Rex", age: 3 }) == "name=Rex age=3"
  assert describe(Busy("nap")) == "Busy"
  let pet: Result<Pet, str> = Result.of(|| try blank())
  assert pet == Ok(Pet { name: "", age: 0 })
  assert same(1, 1)
}
```

- The shapes are `Int(n)`, `Float(c)`, `Bool(c)`, `Str(c)`, `Unit(c)`, `Option(c)`, `List(c)`, `Set(c)`, `Map(c)`, `Array(a)`, `Tuple(fields)`, `Record(fields)` and `Variants(cases)`. `n.text(value)` writes an integer and `n.parse(text)` reads one, as an `Option<T>`. The others have `c.get(value)` and `c.make(x)`.
- A field has `f.name()`, `f.index()` from 0 and `f.get(record)`. `fields.build(|f| …)` makes the record from a value for each field. A case has `c.name()`, `c.get(value)`, an `Option` of the payload's tuple, and `c.make(payload)`.
- What `f.get` gives has a type of its own, which has no name and no bound. Pass it to a generic function, as `describe` does. It can't be stored outside the loop.
- `if T: Show { … } else { … }` tests a bound, and `T` has it in the branch.
- `comptime` goes before a `for`, an `if` or a `match` on what is known while compiling. It changes no result.

## Value parameters

```stilt
type Mod<p: i64> = { value: i64 }

impl<p: i64> Mod<p> {
  fn of(n: i64) -> Mod<p> { Mod { value: n.rem_euclid(p) } }
  fn times(self, other: Mod<p>) -> Mod<p> { Mod.of(self.value * other.value) }
}

test "value parameters" {
  let a: Mod<7> = Mod.of(10)
  assert a.times(a).value == 2
}
```

A value parameter has an integer type or `bool`. A call finds it from the types of its arguments or from the type expected of its result, and never writes it.

## Pattern macros

```stilt
type Color = { name: str, code: i64 }

syntax colors {
  [$($name: expr => $code: expr);+] => [$(Color { name: $name, code: $code }),+]
}

syntax unless {
  ($cond: expr) $body: block => if !($cond) $body
}

test "macros" {
  assert colors!["red" => 1; "blue" => 2].map(.code) == [1, 2]
  var n = 0
  unless!(n == 1) { n = 5 }
  assert n == 5
}
```

A macro is used with `!`, and its first arm that matches is written in place of the use. A fragment is an `expr`, `block`, `pattern`, `type`, `name` (lower case) or `Name` (upper case). `$( … ),*` repeats, with `,`, `;` or nothing between, and `+` needs one at least. Between repeated statements, write `;`. A template can `return` or `raise` in the function that uses it.
