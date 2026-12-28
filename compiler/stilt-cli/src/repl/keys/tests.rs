//! Tests of the types that keys name: through the arguments, the fields and the payloads of the
//! types that a binding's type names, and not those of its other parts.

use stilt_db::{Database, program, source_file};
use stilt_hir::hir::Item;
use stilt_types::ty::Ty;

const PROGRAM: &str = "\
use std.collections

type Id = { n: i64 }

type Key = { id: Id }

type Other = { a: i64 }

type Index = { by: Map<Key, Other> }

type Table<A, B> = { rows: List<Map<(B, i64), A>> }

type Outer<A, B> = { it: Table<B, A> }

type Tree<T> = Leaf | Node(T, Tree<T>, Set<T>)

type Grown<T> = { it: T, more: Option<Grown<(T, T)>>, last: Option<collections.Heap<T>> }

fn main() {}
";

/// The types of the program that the keys of `ty` name, in the order of their names.
fn keys(ty: &Ty) -> Vec<String> {
    let db = Database::default();
    let main = source_file(&db, "main.lt".into(), vec!["main".into()], PROGRAM.into());
    let interface = stilt_mir::interface_of(&db, program(&db, vec![main]));
    let mut names: Vec<String> = (super::of(&interface, ty).iter())
        .filter(|i| *i.home == *"main")
        .map(|i| i.name.to_string())
        .collect();
    names.sort_unstable();
    names
}

fn con(home: &str, name: &str, args: Vec<Ty>) -> Ty {
    let item = Item {
        home: home.into(),
        name: name.into(),
    };
    Ty::Con(item, args)
}

/// A type of the program, with the types `args` of the program as its arguments.
fn of(name: &str, args: &[&str]) -> Ty {
    let args = args.iter().map(|a| con("main", a, Vec::new())).collect();
    con("main", name, args)
}

#[test]
fn a_key_names_its_types_in_turn() {
    let none: [&str; 0] = [];
    let prelude = |name: &str, args| con("std.prelude", name, args);
    let (key, other) = (|| of("Key", &[]), || of("Other", &[]));
    assert_eq!(keys(&prelude("Map", vec![key(), other()])), ["Id", "Key"]);
    let pair = Ty::Tuple(vec![other(), key()]);
    assert_eq!(keys(&prelude("Set", vec![pair])), ["Id", "Key", "Other"]);
    let heap = con("std.collections", "Heap", vec![other()]);
    assert_eq!(keys(&prelude("List", vec![heap])), ["Other"]);
    let lists = prelude("List", vec![key()]);
    assert_eq!(keys(&prelude("Map", vec![lists, other()])), ["Id", "Key"]);
    // A list, and the values of a map, are no keys.
    assert_eq!(keys(&prelude("List", vec![key()])), none);
    let words = prelude("Map", vec![prelude("str", Vec::new()), key()]);
    assert_eq!(keys(&words), none);
}

#[test]
fn a_type_gives_its_fields_and_its_arguments_to_keys() {
    let none: [&str; 0] = [];
    assert_eq!(keys(&of("Index", &[])), ["Id", "Key"]);
    assert_eq!(keys(&of("Table", &["Other", "Id"])), ["Id"]);
    assert_eq!(keys(&of("Outer", &["Id", "Other"])), ["Id"]);
    // Types that hold themselves, one of them at other arguments.
    assert_eq!(keys(&of("Tree", &["Id"])), ["Id"]);
    assert_eq!(keys(&of("Grown", &["Id"])), ["Id"]);
    assert_eq!(keys(&of("Key", &[])), none);
}
