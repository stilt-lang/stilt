//! Tests that an interface tells each declaration whose meaning an edit changed, and no other: not
//! a body's, nor one that only moved, nor one that is new (repl.bindings-across-edits); and that it
//! tells the facts of bodies that the code of their callers follows.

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
    changes_of(PROGRAM, edits)
}

/// What the interface of `program` says changed when each text of `edits` replaces the one before.
fn changes_of(before: &str, edits: &[(&str, &str)]) -> Vec<String> {
    let mut text = before.to_owned();
    for (from, to) in edits {
        assert!(text.contains(from), "the program holds {from:?}");
        text = text.replace(from, to);
    }
    let of = |text: &str| {
        let db = Database::default();
        let main = source_file(&db, "main.lt".into(), vec!["main".into()], text.into());
        interface_of(&db, program(&db, vec![main]))
    };
    of(before).changes(&of(&text), &[])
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
    // Nor is who may name a declaration.
    for name in ["type Box<T> =", "trait Area", "fn text"] {
        assert_eq!(changes(&[(name, &format!("pub {name}"))]), none, "{name}");
    }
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

/// Bodies whose callers' code follows what they do: which type parameters they reflect on or
/// name, which parameters they write in place, and which traits their bound tests name.
const FACTS: &str = "\
use std.meta

trait Label {
  fn label(self) -> str
}

type Box<T> = { it: T }

impl<T> Box<T> {
  fn text(self) -> str { \"box\" }
}

impl<T> Label for Box<T> {
  fn label(self) -> str { \"label\" }
}

fn named<T>(x: T) -> str { \"named\" }

fn reset(inout xs: List<i64>) without alloc { let _ = xs.len() }

fn tested<T>(x: T) -> str { if T: Show { \"{x}\" } else { \"\" } }

fn main() {}
";

#[test]
fn a_body_tells_the_facts_that_its_callers_follow() {
    for (from, to, change) in [
        (
            "\"named\"",
            "T.name()",
            "changed the type parameters that `named` reflects on or names",
        ),
        (
            "\"box\"",
            "T.name()",
            "changed the type parameters that `Box.text` reflects on or names",
        ),
        (
            "\"label\"",
            "T.name()",
            "changed the type parameters that `Box.label` reflects on or names",
        ),
        (
            "let _ = xs.len()",
            "xs[0] = 0",
            "changed the parameters that `reset` writes in place",
        ),
        (
            "if T: Show {",
            "if T: Label { x.label() } else if T: Show {",
            "changed the traits that bound tests name",
        ),
    ] {
        assert_eq!(
            changes_of(FACTS, &[(from, to)]),
            [change],
            "{from:?} by {to:?}"
        );
    }
    // A new function's facts change nothing: no code compiled before calls it.
    let new = "fn other<T>(x: T) -> str { T.name() }\n\nfn main() {}";
    assert_eq!(
        changes_of(FACTS, &[("fn main() {}", new)]),
        Vec::<String>::new()
    );
}
