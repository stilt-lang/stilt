//! Tests that an interface tells each declaration whose meaning an edit changed, and no other: not
//! a body's, nor one that only moved, nor one that is new (repl.bindings-across-edits).

use stilt_db::{Database, program, source_file};

use super::interface_of;

const PROGRAM: &str = "\
type Box<T> = { it: T }

trait Area {
  fn area(self) -> i64
  fn twice(self) -> i64 { self.area() * 2 }
}

effect Ask {
  fn ask() -> i64
}

const SIZE: i64 = 3

impl<T: Show> Box<T> {
  fn text(self) -> str { \"{self.it}\" }
  fn pair<U>(self, other: U) -> (T, U) { (self.it, other) }
}

impl<T: Show> Area for Box<T> {
  fn area(self) -> i64 { 1 }
}

fn id<T>(x: T, keep: fn(T) -> T) -> T { keep(x) }

fn main() {}
";

/// What the program's interface says changed when each text of `edits` replaces the one before it.
fn changes(edits: &[(&str, &str)]) -> Vec<String> {
    let mut text = PROGRAM.to_owned();
    for (from, to) in edits {
        assert!(text.contains(from), "the program holds {from:?}");
        text = text.replace(from, to);
    }
    let of = |text: &str| {
        let db = Database::default();
        let main = source_file(&db, "main.lt".into(), vec!["main".into()], text.into());
        interface_of(&db, program(&db, vec![main]))
    };
    of(PROGRAM).changes(&of(&text))
}

#[test]
fn a_body_a_place_and_a_new_declaration_change_nothing() {
    let none: Vec<String> = Vec::new();
    assert_eq!(changes(&[("{ 1 }", "{ 7 }"), ("= 3", "= 4")]), none);
    let above = "fn above<T>(x: T) -> T { x }\n\ntype Box<T> =";
    assert_eq!(changes(&[("type Box<T> =", above)]), none);
    let above = "fn other<V>(self, v: V) -> V { v }\n  fn text(self)";
    assert_eq!(changes(&[("fn text(self)", above)]), none);
    // The name of a parameter is no part of what a call relies on.
    assert_eq!(
        changes(&[("(x: T, keep", "(y: T, keep"), ("keep(x)", "keep(y)")]),
        none
    );
}

#[test]
fn each_kind_of_declaration_tells_its_change() {
    for (from, to, change) in [
        ("{ it: T }", "{ it: T, n: i64 }", "changed the type `Box`"),
        (
            "fn area(self) -> i64\n",
            "fn area(self) -> i64 / io\n",
            "changed the trait `Area`",
        ),
        (
            "fn ask() -> i64",
            "fn ask() -> str",
            "changed the effect `Ask`",
        ),
        (
            "SIZE: i64 = 3",
            "SIZE: str = \"3\"",
            "changed the type of the constant `SIZE`",
        ),
        (
            "fn id<T>(x: T,",
            "fn id<T>(inout x: T,",
            "changed the signature of `id`",
        ),
        (
            "fn pair<U>(self, other: U)",
            "fn pair<U>(self, other: T)",
            "changed the signature of `Box.pair`",
        ),
        (
            "fn text(self) -> str",
            "fn text(self) -> str / io",
            "changed the signature of `Box.text`",
        ),
        ("fn id<T>", "fn same<T>", "removed the function `id`"),
    ] {
        assert_eq!(changes(&[(from, to)]), [change], "{from:?} by {to:?}");
    }
}

#[test]
fn an_impl_tells_its_header_apart_from_its_members() {
    let changed = changes(&[("impl<T: Show> Area for", "impl<T: Show + Eq> Area for")]);
    let expected = [
        "changed the impl of `Area` for `Box`",
        "changed the signature of `Box.area`",
    ];
    assert_eq!(changed, expected);
    let removed = changes(&[(
        "impl<T: Show> Area for Box<T> {\n  fn area(self) -> i64 { 1 }\n}\n",
        "",
    )]);
    let expected = [
        "removed the impl of `Area` for `Box`",
        "removed the member `Box.area`",
    ];
    assert_eq!(removed, expected);
}
