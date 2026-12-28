//! Tests of the layout of structs. Expected offsets follow from c.records's rule, worked out by
//! hand, and `stilt-cli`'s tests compare the rule with clang's.

use stilt_db::Database;

use super::*;
use crate::hir::Name;

/// The layout of the record `name` of a module of `text`, with addresses of `address` bytes.
fn of(text: &str, name: &str, address: u64) -> Option<Rc<Layout>> {
    let db = Database::default();
    let file = stilt_db::source_file(
        &db,
        "main.lt".to_owned(),
        vec!["main".to_owned()],
        format!("use std.c\nuse std.array\n{text}\n").into_bytes(),
    );
    let program = stilt_db::program(&db, vec![file]);
    let decls = crate::decls::Queried { db: &db, program };
    let item = Item {
        home: Name::from("main"),
        name: Name::from(name),
    };
    layout(&decls, &Ty::Con(item, Vec::new()), address)
}

/// The offsets of a struct's members, then its size and alignment.
fn numbers(l: &Layout) -> (Vec<u64>, u64, u64) {
    let Form::Members(members) = &l.form else {
        panic!("a struct, not {l:?}");
    };
    (members.iter().map(|m| m.offset).collect(), l.size, l.align)
}

fn placed(text: &str, name: &str, address: u64) -> (Vec<u64>, u64, u64) {
    numbers(&of(text, name, address).expect("a C record"))
}

#[test]
fn each_field_stands_at_a_multiple_of_its_alignment() {
    let text = "type Mixed = { a: u8, b: i32, c: bool, d: i16, e: f64, f: u8 }";
    assert_eq!(placed(text, "Mixed", 8), (vec![0, 4, 8, 10, 16, 24], 32, 8));
}

#[test]
fn an_address_is_as_wide_as_the_targets() {
    let text = "type Text = { len: u16, at: c.Ptr<u8>, name: c.Str, kind: i8 }";
    assert_eq!(placed(text, "Text", 8), (vec![0, 8, 16, 24], 32, 8));
    assert_eq!(placed(text, "Text", 4), (vec![0, 4, 8, 12], 16, 4));
}

#[test]
fn arrays_and_records_stand_inside() {
    let text = "type Inner = { x: i32, y: u8 }\n\
                type Outer = { tag: u8, all: array.Array<Inner, 3>, bytes: array.Array<u8, 5>, last: i16 }";
    assert_eq!(placed(text, "Inner", 8), (vec![0, 4], 8, 4));
    assert_eq!(placed(text, "Outer", 8), (vec![0, 4, 28, 34], 36, 4));
}

/// A record that one points at, which holds the first, has its own layout wherever it stands.
#[test]
fn a_record_pointed_at_is_laid_out_by_itself() {
    let text = "type Owner = { first: c.Ptr<Pair>, id: i32 }\n\
                type Pair = { owner: Owner, count: i64 }\n\
                type Both = { owner: Owner, pair: Pair, last: i8 }";
    assert_eq!(placed(text, "Both", 8), (vec![0, 16, 40], 48, 8));
    assert_eq!(placed(text, "Both", 4), (vec![0, 8, 24], 32, 8));
}

/// A record inside itself through an array has no size, whichever record of the cycle is asked for
/// and however many arrays it stands in itself. An address inside the array ends the cycle.
#[test]
fn a_record_inside_itself_through_an_array_has_no_layout() {
    let text = "type Two = { x: i32, more: array.Array<Two, 2> }\n\
                type One = { more: array.Array<One, 1> }\n\
                type Left = { x: i32, rights: array.Array<Right, 2> }\n\
                type Right = { left: Left, y: i32 }\n\
                type Outside = { all: array.Array<Left, 3> }\n\
                type Pointing = { at: c.Ptr<Two> }";
    for name in ["Two", "One", "Left", "Right", "Outside", "Pointing"] {
        for address in [4, 8] {
            assert_eq!(of(text, name, address), None, "{name}");
        }
    }
    let text = "type Tree = { x: i32, kids: array.Array<c.Ptr<Tree>, 3> }\n\
                type Pair = { x: i32, y: u8 }\n\
                type Both = { all: array.Array<Pair, 2>, one: Pair, more: array.Array<Pair, 1> }";
    assert_eq!(placed(text, "Tree", 8), (vec![0, 8], 32, 8));
    assert_eq!(placed(text, "Tree", 4), (vec![0, 4], 16, 4));
    assert_eq!(placed(text, "Both", 8), (vec![0, 16, 24], 32, 4));
}

/// A record directly inside itself is E0309, so C's rule adds no error, inside an array or not.
#[test]
fn a_record_directly_inside_itself_is_held() {
    let text = "type Link = { value: i64, next: Link }\n\
                type Links = { all: array.Array<Link, 2> }";
    assert!(of(text, "Link", 8).is_some());
    assert!(of(text, "Links", 8).is_some());
}

/// Each record holds the one before twice, so the last holds 2^60 numbers: its layout is computed
/// once for each record, and the next is past the size that C holds.
#[test]
fn nested_records_are_computed_once_each() {
    let records: Vec<String> = (1..=60)
        .map(|i| format!("type R{i} = {{ a: R{0}, b: R{0} }}\n", i - 1))
        .collect();
    let text = format!("type R0 = {{ a: i32, b: i32 }}\n{}", records.concat());
    let last = of(&text, "R59", 8).expect("a C record");
    assert_eq!(last.size, 1 << 62);
    assert_eq!(of(&text, "R60", 8), None);
}

#[test]
fn sizes_stay_under_two_to_the_sixty_third() {
    let bytes = |n: &str| format!("type Bytes = {{ all: array.Array<u8, {n}> }}");
    let most = "9223372036854775807";
    assert_eq!(
        of(&bytes(most), "Bytes", 8).map(|l| l.size),
        Some((1 << 63) - 1)
    );
    let words = "type Words = { all: array.Array<i64, 1152921504606846976> }";
    assert_eq!(of(words, "Words", 8), None);
    // The bytes fit, and the padding after them doesn't.
    let padded = format!("type Padded = {{ all: array.Array<u8, {most}>, n: i64 }}");
    assert_eq!(of(&padded, "Padded", 8), None);
}

#[test]
fn a_field_that_c_cant_hold_leaves_none() {
    for field in [
        "str",
        "List<i64>",
        "()",
        "Array<u8, 0>",
        "Option<i64>",
        "Handle",
        "c.Ptr<str>",
    ] {
        let field = field.replace("Array", "array.Array");
        let text = format!("type Handle = {{}}\ntype One = {{ n: i64, bad: {field} }}");
        assert_eq!(of(&text, "One", 8), None, "{field}");
    }
    let text = "type Handle = {}\ntype One = { at: c.Ptr<Handle>, any: c.Ptr<()> }";
    assert_eq!(placed(text, "One", 8), (vec![0, 8], 16, 8));
}
