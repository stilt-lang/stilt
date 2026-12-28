//! C records against C (c.records): the layout that both back ends and the runtime use has the
//! offsets, sizes and alignments that the pinned clang gives the same structs on each target; and
//! a program for WebAssembly, whose addresses are of 4 bytes, lends C lists of records and of
//! addresses. `just run` runs the conformance suite's tests of C records, debug and release.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use stilt_db::{Database, Program};
use stilt_hir::decls::Queried;
use stilt_hir::foreign::{Form, Layout, layout};
use stilt_hir::hir::{Item, Name, Ty};

mod common;

/// Records, each with the members of the C struct of the same name in [`STRUCTS`].
const RECORDS: &str = "use std.array\nuse std.c\n\n\
    type Tm = { second: i32, minute: i32, hour: i32, day: i32, month: i32, year: i32, \
    weekday: i32, yearday: i32, dst: i32, offset: i64, zone: c.Str }\n\
    type Stream = { next_in: c.Ptr<u8>, avail_in: u32, total_in: u64, next_out: c.Ptr<u8>, \
    avail_out: u32, total_out: u64, msg: c.Str, state: c.Ptr<()>, zalloc: c.Ptr<()>, \
    data_type: i32, adler: u64, reserved: u64 }\n\
    type Widths = { a: i8, b: i16, c: i8, d: i32, e: bool, f: i64, g: u8, h: f32, i: u16, j: f64, \
    k: bool }\n\
    type Small = { a: u8, b: u16 }\n\
    type Odd = { bytes: array.Array<u8, 5> }\n\
    type Nested = { tag: u8, all: array.Array<Small, 3>, odd: array.Array<Odd, 2>, last: i16 }\n\
    type Node = { flag: bool, next: c.Ptr<Node>, name: array.Array<u8, 9>, link: c.Ptr<c.Str> }\n\
    type Table = { count: u16, nodes: array.Array<array.Array<Node, 2>, 3>, end: i8 }\n\
    type Owner = { first: c.Ptr<Pair>, id: i32 }\n\
    type Pair = { owner: Owner, count: i64 }\n\
    type Both = { owner: Owner, pair: Pair, last: i8 }\n";

/// The same structs as C declares them, whose members have the records' names.
const STRUCTS: &str = "typedef signed char i8; typedef short i16; typedef int i32;\n\
    typedef long long i64; typedef unsigned char u8; typedef unsigned short u16;\n\
    typedef unsigned int u32; typedef unsigned long long u64;\n\
    struct Tm { i32 second, minute, hour, day, month, year, weekday, yearday, dst; i64 offset; \
    const char *zone; };\n\
    struct Stream { u8 *next_in; u32 avail_in; u64 total_in; u8 *next_out; u32 avail_out; \
    u64 total_out; const char *msg; void *state; void *zalloc; i32 data_type; u64 adler; \
    u64 reserved; };\n\
    struct Widths { i8 a; i16 b; i8 c; i32 d; _Bool e; i64 f; u8 g; float h; u16 i; double j; \
    _Bool k; };\n\
    struct Small { u8 a; u16 b; };\n\
    struct Odd { u8 bytes[5]; };\n\
    struct Nested { u8 tag; struct Small all[3]; struct Odd odd[2]; i16 last; };\n\
    struct Node { _Bool flag; struct Node *next; u8 name[9]; const char **link; };\n\
    struct Table { u16 count; struct Node nodes[3][2]; i8 end; };\n\
    struct Pair;\n\
    struct Owner { struct Pair *first; i32 id; };\n\
    struct Pair { struct Owner owner; i64 count; };\n\
    struct Both { struct Owner owner; struct Pair pair; i8 last; };\n";

const NAMES: [&str; 11] = [
    "Tm", "Stream", "Widths", "Small", "Odd", "Nested", "Node", "Table", "Owner", "Pair", "Both",
];

/// The triple that clang compiles each target's C for, and the width of its addresses.
const TARGETS: [(&str, u64); 4] = [
    ("arm64-apple-macos11", 8),
    ("x86_64-unknown-linux-musl", 8),
    ("aarch64-unknown-linux-musl", 8),
    ("wasm32-wasip1", 4),
];

fn tools() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target")
}

/// The layout of the record `name` of `program`.
fn laid_out(db: &Database, program: Program, name: &str, address: u64) -> Layout {
    let item = Item {
        home: Name::from("main"),
        name: Name::from(name),
    };
    let found = layout(
        &Queried { db, program },
        &Ty::Con(item, Vec::new()),
        address,
    );
    found.expect("a C record").as_ref().clone()
}

/// What clang checks of the struct `name`: that each of its members stands where `l` says, and
/// its size and alignment.
fn assertions(out: &mut String, name: &str, l: &Layout) {
    let Form::Members(members) = &l.form else {
        panic!("{name} is a struct, not {l:?}");
    };
    let mut says = |what: &str, n: u64| {
        let _ = writeln!(out, "_Static_assert({what} == {n}ULL, \"{what} is {n}\");");
    };
    for m in members {
        let of = format!("__builtin_offsetof(struct {name}, {})", m.name);
        says(&of, m.offset);
    }
    says(&format!("sizeof(struct {name})"), l.size);
    says(&format!("_Alignof(struct {name})"), l.align);
}

/// The offsets, sizes and alignments of every struct are clang's, on each of the four targets.
#[test]
fn the_layout_is_the_one_clang_gives() {
    let db = Database::default();
    let module = vec!["main".to_owned()];
    let text = RECORDS.as_bytes().to_vec();
    let file = stilt_db::source_file(&db, "main.lt".to_owned(), module, text);
    let program = stilt_db::program(&db, vec![file]);
    let dir = common::directory("c-records", "layout");
    for (triple, address) in TARGETS {
        let mut c = STRUCTS.to_owned();
        for name in NAMES {
            assertions(&mut c, name, &laid_out(&db, program, name, address));
        }
        let path = dir.join(format!("{triple}.c"));
        fs::write(&path, &c).expect("the file can be written");
        let checked = Command::new(tools().join("stilt-toolchain/clang/bin/clang"))
            .args(["-std=c17", "-fsyntax-only", "-Werror", "-target", triple])
            .arg(&path)
            .output()
            .expect("the pinned clang runs");
        let stderr = String::from_utf8_lossy(&checked.stderr);
        assert!(checked.status.success(), "{triple}: {stderr}");
    }
}

/// A program for WebAssembly, whose `long`, `size_t` and addresses are of 4 bytes. `strtol` writes
/// an address into a list of one, `gmtime_r` fills a record that holds one, and a list of
/// addresses is read back in the order it was lent. An `Entry` is an address at 0 and an `i64`
/// at 8, so 16 bytes, and a `Named` two addresses and a byte, so 12.
const PROGRAM: &str = "use std.c\n\n\
    type Tm = { second: i32, minute: i32, hour: i32, day: i32, month: i32, year: i32, \
    weekday: i32, yearday: i32, dst: i32, offset: i32, zone: c.Str }\n\n\
    type Entry = { name: c.Str, value: i64 }\n\n\
    type Named = { first: c.Str, second: c.Str, kind: u8 }\n\n\
    extern fn strtol(text: c.Str, end: c.Ptr<c.Str>, base: i32) -> i32\n\n\
    extern fn gmtime_r(time: c.Ptr<i64>, tm: c.Ptr<Tm>) -> c.Ptr<Tm>\n\n\
    fn number(text: str) -> (i32, str) {\n  \
    text.with_c_str(|s| {\n    \
    var end: List<c.Str> = [c.zero()]\n    \
    let n = unsafe because \"end holds one address\" { end.with_mut_ptr(|p| strtol(s, p, 10)) }\n    \
    (n, unsafe because \"strtol points end into s\" { end[0].to_str() })\n  \
    })\n}\n\n\
    fn date(seconds: i64) -> str {\n  \
    var tm: List<Tm> = [c.zero()]\n  \
    let found = tm.with_mut_ptr(|out| [seconds].with_ptr(|time| {\n    \
    unsafe because \"out has room for one struct tm\" { gmtime_r(time, out) }\n  \
    }))\n  \
    \"{found.is_null()} {tm[0].year + 1900}-{tm[0].month + 1}-{tm[0].day}\"\n}\n\n\
    fn main() / io {\n  \
    print(\"{number(\"42abc\")}\")\n  \
    print(date(1_700_000_000))\n  \
    let entry: c.Ptr<Entry> = c.null()\n  \
    let named: c.Ptr<Named> = c.null()\n  \
    let address: c.Ptr<c.Ptr<u8>> = c.null()\n  \
    print(\"{entry.offset(1).address()} {named.offset(1).address()} {address.offset(1).address()}\")\n  \
    let at: List<c.Ptr<Entry>> = [entry.offset(1), entry.offset(2), entry.offset(3)]\n  \
    let back = at.with_ptr(|p| unsafe because \"p holds three addresses\" { p.read_list(3) })\n  \
    print(\"{back.map(|p| p.address())}\")\n  \
    let second = at.with_ptr(|p| unsafe because \"p holds three addresses\" { p.offset(1).read() })\n  \
    print(\"{second.address()}\")\n}\n";

const EXPECTED: &str = "(42, \"abc\")\nfalse 2023-11-14\n16 12 4\n[16, 32, 48]\n32\n";

/// Addresses that were in C's memory, in 4 bytes, against the ones a program holds in a word: as a
/// list's elements, a map's keys and a record's field, by each of the prelude's traits. The last ones
/// are of the upper half of the 4 bytes, which reading them back doesn't extend as a sign.
const COMPARED: &str = r#"use std.c

type Link = { to: c.Ptr<i32>, n: i32 }

extern fn memchr(text: c.Str, byte: i32, count: u32) -> c.Str

fn at(n: i64) -> c.Ptr<i32> {
  let start: c.Ptr<i32> = c.null()
  start.offset(n)
}

fn main() / io {
  let held = [at(3), at(1), at(2)]
  let read = held.with_ptr(|p| unsafe because "p holds three addresses" { p.read_list(3) })
  print("{read == held} {read.contains(at(2))} {read.sorted() == [at(1), at(2), at(3)]} {read}")
  let names = Map.from_entries([(at(1), "one"), (at(2), "two")])
  print("{names.get(read[2])} {names.get(read[0])}")
  let links = [Link { to: at(1), n: 5 }, Link { to: at(2), n: 6 }]
  let back = links.with_ptr(|p| unsafe because "p holds two links" { p.read_list(2) })
  print("{back == links} {back[1].to == read[2]} {back[0] < back[1]} {back[1]}")
  "hat".with_c_str(|s| {
    let found = unsafe because "s holds three bytes" { memchr(s, 104, 3) }
    print("{found == s} {[s].contains(found)} {"{found}" == "{s}"}")
  })
  let high = [at(536_870_912), at(1_073_741_823)]
  let again = high.with_ptr(|p| unsafe because "p holds two addresses" { p.read_list(2) })
  print("{again == high} {at(1) < again[0]} {again}")
}
"#;

const COMPARISONS: &str = "true true true [12, 4, 8]\n\
    Some(\"two\") None\n\
    true true true Link { to: 8, n: 6 }\n\
    true true true\n\
    true true [2147483648, 4294967292]\n";

#[test]
fn addresses_are_of_four_bytes_on_webassembly() {
    prints_on_webassembly("wasm", PROGRAM, EXPECTED);
}

#[test]
fn addresses_compare_and_print_by_their_number_on_webassembly() {
    prints_on_webassembly("wasm-compared", COMPARED, COMPARISONS);
}

/// The program's debug and release builds for WebAssembly print `expected`.
fn prints_on_webassembly(name: &str, program: &str, expected: &str) {
    let path = common::file("c-records", name, program);
    let dir = path.parent().expect("a directory");
    for args in [&[][..], &["--release"][..]] {
        let module = dir.join("program.wasm");
        let built = Command::new(env!("CARGO_BIN_EXE_stilt"))
            .args(["build", "--target", "wasm32-wasip1"])
            .args(args)
            .arg("-o")
            .arg(&module)
            .arg(&path)
            .env("STILT_HOME", dir.join("home"))
            .env_remove("STILT_CC")
            .output()
            .expect("stilt runs");
        assert!(built.status.success(), "{built:?}");
        let ran = Command::new(tools().join("wasm-tools/wasmtime/wasmtime"))
            .args(["run", "-W", "timeout=30s"])
            .arg(&module)
            .output()
            .expect("wasmtime runs");
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), expected);
    }
    common::stop_engine(dir, &path);
}
