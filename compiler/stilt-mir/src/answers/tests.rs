//! Tests that an edit makes an impl of `Hash`, `Eq` or `Ord` answer otherwise when it changes code
//! that the impl's members reach, or puts the impl in the place of a structural one, and that any
//! other edit changes no answer (repl.bindings-across-edits).

use stilt_db::{Database, program, source_file};

use super::answers_of;
use crate::interface_of;

/// `Key` reaches functions and constants, `Id` an impl of another trait through a bound, and
/// `Outer` the impls of `Id` through the structural ones of `Inner`.
const PROGRAM: &str = "\
type Key = { id: i64, name: str }

type Id = { n: i64 }

type Inner = { id: Id }

type Outer = { inner: Inner }

type Plain = { a: i64 }

type Job = { run: fn() -> i64 }

type Table<T> = { rows: Map<T, i64> }

const SEED: i64 = 40

const BASE: i64 = SEED + 1

const STEPS: List<i64> = [1, 2]

fn turned(n: i64) -> i64 { n * 3 + BASE }

fn mixed(n: i64) -> u64 { (turned(n) + STEPS[0]).hash() }

fn apart(n: i64) -> i64 { n + 1 }

fn label<T: Show>(x: T) -> str { \"{x}\" }

impl Key {
  fn renamed(self) -> Key { Key { ..self, name: \"\" } }
}

impl Eq for Key {
  fn eq(self, other: Key) -> bool { self.id == other.id }
}

impl Hash for Key {
  fn hash(self) -> u64 { mixed(self.renamed().id) }
}

impl Show for Id {
  fn show(self) -> str { \"id {self.n}\" }
}

impl Eq for Id {
  fn eq(self, other: Id) -> bool { self.n == other.n }
}

impl Hash for Id {
  fn hash(self) -> u64 { label(self).hash() }
}

impl Eq for Outer {
  fn eq(self, other: Outer) -> bool { self.inner == other.inner }
}

impl Hash for Outer {
  fn hash(self) -> u64 { self.inner.hash() }
}

fn main() {}
";

/// The impls that answer otherwise when each text of `edits` replaces the one before it, each as
/// the trait and the type. The edits leave no error.
fn changed(edits: &[(&str, &str)]) -> Vec<String> {
    let mut text = PROGRAM.to_owned();
    for (from, to) in edits {
        assert!(text.contains(from), "the program holds {from:?}");
        text = text.replace(from, to);
    }
    assert_eq!(errors(&text), [""; 0], "{edits:?}");
    between(PROGRAM, &text)
}

/// The codes of the errors of a program.
fn errors(text: &str) -> Vec<String> {
    let db = Database::default();
    let main = source_file(&db, "main.lt".into(), vec!["main".into()], text.into());
    let found = stilt_types::check(&db, program(&db, vec![main]));
    let errors = found.iter().filter(|d| d.diagnostic.is_error());
    errors.map(|d| d.diagnostic.code.to_string()).collect()
}

/// The impls that answer otherwise in the program `after` than in the program `before`.
fn between(before: &str, after: &str) -> Vec<String> {
    let of = |text: &str| {
        let db = Database::default();
        let main = source_file(&db, "main.lt".into(), vec!["main".into()], text.into());
        let program = program(&db, vec![main]);
        (answers_of(&db, program), interface_of(&db, program))
    };
    let ((before, declared), (after, _)) = (of(before), of(after));
    let changed = before.changed(&after, &declared);
    let shown = changed
        .iter()
        .map(|(t, c)| format!("{} {}", t.name, c.name));
    shown.collect()
}

#[test]
fn code_that_a_member_reaches_changes_its_answers() {
    let key: &[&str] = &["Hash Key"];
    for (from, to, impls) in [
        ("mixed(self.renamed().id)", "mixed(self.id + 1)", key),
        ("n * 3 + BASE", "n * 5 + BASE", key),
        // A constant, one that another constant's value is computed from, and one of a list.
        ("SEED + 1", "SEED + 2", key),
        ("SEED: i64 = 40", "SEED: i64 = 41", key),
        ("[1, 2]", "[2, 2]", key),
        // Which field an update replaces, and with what.
        ("..self, name: \"\"", "..self, id: 0", key),
        ("..self, name: \"\"", "..self, name: \"a\"", key),
        (
            "self.id == other.id",
            "self.name == other.name",
            &["Eq Key"],
        ),
        // Through the bound of `label`, and then through the structural impl of `Inner`.
        (
            "\"id {self.n}\"",
            "\"no {self.n}\"",
            &["Hash Id", "Hash Outer"],
        ),
        (
            "self.n == other.n",
            "other.n == self.n",
            &["Eq Id", "Eq Outer"],
        ),
    ] {
        assert_eq!(changed(&[(from, to)]), impls, "{from:?} by {to:?}");
    }
}

#[test]
fn other_edits_change_no_answer() {
    let none: [&str; 0] = [];
    for (from, to) in [
        ("{ n + 1 }", "{ n + 2 }"),
        // A line above, a comment, a layout and the name of a parameter.
        ("type Key", "// Keys.\n\ntype Key"),
        ("{ mixed(self", "{\n    // By its id.\n    mixed(self"),
        (
            "fn turned(n: i64) -> i64 { n *",
            "fn turned(k: i64) -> i64 { k *",
        ),
        // The same value, written otherwise.
        ("SEED + 1", "41"),
        // A new declaration, and an impl of another trait that no member reaches.
        ("fn main", "fn other() -> i64 { 1 }\n\nfn main"),
        (
            "fn main",
            "impl Show for Key {\n  fn show(self) -> str { self.name }\n}\n\nfn main",
        ),
    ] {
        assert_eq!(changed(&[(from, to)]), none, "{from:?} by {to:?}");
    }
}

/// An impl of `Ord` for `ty`, before `main`.
fn ordered(ty: &str) -> String {
    let generic = if ty.ends_with("<T>") { "<T>" } else { "" };
    let compare = format!("fn compare(self, other: {ty}) -> Ordering {{ Equal }}");
    format!("impl{generic} Ord for {ty} {{\n  {compare}\n}}\n\nfn main")
}

#[test]
fn an_impl_in_the_place_of_a_structural_one_answers_otherwise() {
    let gains = |ty: &str| changed(&[("fn main", ordered(ty).as_str())]);
    assert_eq!(gains("Plain"), ["Ord Plain"]);
    // The members of `Outer` compare no order, so its own don't follow.
    assert_eq!(gains("Inner"), ["Ord Inner"]);
    // No value of these types was in a heap: a function has no order, and a map neither.
    let none: [&str; 0] = [];
    assert_eq!(gains("Job"), none);
    assert_eq!(gains("Table<T>"), none);
    // Nor of one that is new.
    let new = "type New = { a: i64 }\n\n".to_owned() + &ordered("New");
    assert_eq!(changed(&[("fn main", new.as_str())]), none);

    let with = |of: &str| PROGRAM.replace("fn main", of);
    assert_eq!(between(&with(&ordered("Plain")), PROGRAM), ["Ord Plain"]);

    // A type with an `Eq` of its own has no structural `Hash` (traits.hash-follows-written-eq).
    let eq = "impl Eq for Plain {\n  fn eq(self, other: Plain) -> bool { true }\n}\n\n";
    let hash = "impl Hash for Plain {\n  fn hash(self) -> u64 { 7 }\n}\n\n";
    let (alone, both) = (
        with(&format!("{eq}fn main")),
        with(&format!("{eq}{hash}fn main")),
    );
    assert_eq!(between(&alone, &both), none);
    assert_eq!(between(PROGRAM, &both), ["Eq Plain", "Hash Plain"]);
}

/// `label` shows an `Id` for the `hash` of `Id`, by the impl that the program writes or by the
/// structural one.
#[test]
fn an_impl_of_another_trait_in_the_place_of_a_structural_one_changes_what_calls_it() {
    let show = "impl Show for Id {\n  fn show(self) -> str { \"id {self.n}\" }\n}\n\n";
    let structural = PROGRAM.replace(show, "");
    assert_ne!(structural, PROGRAM);
    assert_eq!(errors(&structural), [""; 0]);
    assert_eq!(between(PROGRAM, &structural), ["Hash Id", "Hash Outer"]);
    assert_eq!(between(&structural, PROGRAM), ["Hash Id", "Hash Outer"]);
}

#[test]
fn an_error_changes_the_answers_that_reach_it_alone() {
    let with = |from: &str| between(PROGRAM, &PROGRAM.replace(from, "missing"));
    assert_eq!(with("n * 3 + BASE"), ["Hash Key"]);
    let none: [&str; 0] = [];
    assert_eq!(with("n + 1"), none);
}

/// Impls for a type of any size, whose code is compiled for each size that a program gives it, and
/// for a type of any argument.
const GENERIC: &str = "\
use std.array

type Grid<n: i64> = { cells: array.Array<i64, n> }

type Box<T> = { it: T }

fn first<n: i64>(xs: array.Array<i64, n>) -> i64 { xs[0] * 3 }

fn twice<T: Hash>(x: T) -> u64 { x.hash() ^ 2 }

impl<n: i64> Eq for Grid<n> {
  fn eq(self, other: Grid<n>) -> bool { self.cells == other.cells }
}

impl<n: i64> Hash for Grid<n> {
  fn hash(self) -> u64 { first(self.cells).hash() }
}

impl<T: Eq> Eq for Box<T> {
  fn eq(self, other: Box<T>) -> bool { self.it == other.it }
}

impl<T: Hash + Eq> Hash for Box<T> {
  fn hash(self) -> u64 { twice(self.it) }
}

fn main() {}
";

#[test]
fn the_members_of_generic_impls_are_followed() {
    for (from, to, answers) in [
        ("xs[0] * 3", "xs[0] * 5", "Hash Grid"),
        ("x.hash() ^ 2", "x.hash() ^ 3", "Hash Box"),
    ] {
        let after = GENERIC.replace(from, to);
        assert_ne!(after, GENERIC, "the program holds {from:?}");
        assert_eq!(errors(&after), [""; 0]);
        assert_eq!(between(GENERIC, &after), [answers], "{from:?} by {to:?}");
    }
}
