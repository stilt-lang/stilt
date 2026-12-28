//! `stilt migrate` over packages of 2027 (editions.renames and editions.migrate).

use std::path::{Path, PathBuf};

use super::command;

/// A package in a directory of its own, named for the test, holding `files`.
fn package(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stilt-migrate-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(path, text).expect("the file");
    }
    dir
}

fn read(dir: &Path, path: &str) -> String {
    std::fs::read_to_string(dir.join(path)).expect("the file")
}

/// Uses of renamed methods, and of methods of other types that keep the same names.
const MAIN: &str = "use sets\n\nfn main() / io {\n  var xs = [1, 2]\n  let _ = xs.remove(0)\n  \
                    print(\"{\"ab\".find(\"b\")} {sets.has(xs, 2)} {xs.find(|x| x > 1)}\")\n}\n";
const SETS: &str = "pub fn has(xs: List<i64>, x: i64) -> bool {\n  \
                    var seen = Set.from_list(xs)\n  seen.remove(x)\n  \
                    \"{seen.to_list()}\".count(\"2\") == 0\n}\n";

/// `MAIN` and `SETS` as `stilt migrate` leaves them.
const MAIN_2028: &str = "use sets\n\nfn main() / io {\n  var xs = [1, 2]\n  \
                         let _ = xs.remove_at(0)\n  print(\"{\"ab\".index_of(\"b\")} \
                         {sets.has(xs, 2)} {xs.find(|x| x > 1)}\")\n}\n";
const SETS_2028: &str = "pub fn has(xs: List<i64>, x: i64) -> bool {\n  \
                         var seen = Set.from_list(xs)\n  seen.remove(x)\n  \
                         \"{seen.to_list()}\".count_of(\"2\") == 0\n}\n";

#[test]
fn a_package_of_2027_moves_to_2028() {
    let dir = package(
        "moves",
        &[
            (
                "stilt.toml",
                "[package]\nname = \"app\"\nedition = \"2027\"\n",
            ),
            ("src/main.lt", MAIN),
            ("src/sets.lt", SETS),
        ],
    );
    let report = command(&dir);
    assert_eq!(report.status, 0, "{}", report.stderr);
    let expected = "src/main.lt:5: remove_at, for remove\n\
                    src/main.lt:6: index_of, for find\n\
                    src/sets.lt:4: count_of, for count\n\
                    app: edition 2027 → 2028, 2 files rewritten\n";
    assert_eq!(report.stdout, expected);
    assert_eq!(read(&dir, "src/main.lt"), MAIN_2028);
    assert_eq!(read(&dir, "src/sets.lt"), SETS_2028);
    let manifest = "[package]\nname = \"app\"\nedition = \"2028\"\n";
    assert_eq!(read(&dir, "stilt.toml"), manifest);
    let again = command(&dir);
    assert_eq!(again.stdout, "app: edition 2028, the newest\n");
}

#[test]
fn a_manifest_without_an_edition_gains_one() {
    let dir = package(
        "gains",
        &[
            ("stilt.toml", "[package]\nname = \"app\"\n"),
            ("src/main.lt", MAIN),
            ("src/sets.lt", SETS),
        ],
    );
    assert_eq!(command(&dir).status, 0);
    let manifest = "[package]\nname = \"app\"\nedition = \"2028\"\n";
    assert_eq!(read(&dir, "stilt.toml"), manifest);
    let bare = package(
        "bare",
        &[("stilt.toml", ""), ("src/main.lt", "fn main() {}\n")],
    );
    assert_eq!(command(&bare).status, 0);
    assert_eq!(
        read(&bare, "stilt.toml"),
        "[package]\nedition = \"2028\"\n\n"
    );
}

/// The report of moving a package of 2027 that holds `files`, with its directory.
fn moved(test: &str, files: &[(&str, &str)]) -> (PathBuf, String) {
    let manifest = (
        "stilt.toml",
        "[package]\nname = \"app\"\nedition = \"2027\"\n",
    );
    let dir = package(test, &[&[manifest], files].concat());
    let report = command(&dir);
    assert_eq!(report.status, 0, "{}{}", report.stdout, report.stderr);
    (dir, report.stdout)
}

/// editions.migrate: a name that a template writes is rewritten there, when every use of the macro
/// gives it the renamed method. A fragment's name is the use's.
#[test]
fn a_template_is_rewritten_where_it_is_written() {
    let main = "syntax first {\n  ($text: expr, $part: expr) => $text.find($part) else -1\n}\n\n\
                syntax same { ($e: expr) => $e == $e }\n\n\
                fn main() / io {\n  print(\"{first!(\"ab\", \"b\")} {first!(\"abc\", \"c\")}\")\n  \
                print(\"{same!(\"aa\".count(\"a\"))}\")\n}\n";
    let (dir, report) = moved("template", &[("src/main.lt", main)]);
    let expected = "src/main.lt:2: index_of, for find\n\
                    src/main.lt:9: count_of, for count\n\
                    app: edition 2027 → 2028, 1 file rewritten\n";
    assert_eq!(report, expected);
    let new = main
        .replace("$text.find", "$text.index_of")
        .replace(".count(", ".count_of(");
    assert_eq!(read(&dir, "src/main.lt"), new);
}

/// editions.migrate: a template whose name no use reads, or whose uses give it methods of several
/// types, is left, and named after the rewritten ones.
#[test]
fn a_template_that_no_use_reads_is_left_and_named() {
    let macros = "pub syntax first {\n  ($xs: expr, $x: expr) => $xs.find($x)\n}\n\n\
                  pub syntax out {\n  ($xs: name, $i: expr) => $xs.remove($i)\n}\n";
    let main = "use macros\n\nfn main() / io {\n  var xs = [5, 6, 7]\n  var seen = Set.from_list(xs)\n  \
                let _ = macros.out!(xs, 1)\n  macros.out!(seen, 7)\n  \
                print(\"{xs} {seen} {\"ab\".rfind(\"b\")}\")\n}\n";
    let dir = package(
        "left",
        &[
            ("stilt.toml", "[package]\nname = \"app\"\n"),
            ("src/macros.lt", macros),
            ("src/main.lt", main),
        ],
    );
    let report = command(&dir);
    let expected = "src/main.lt:8: last_index_of, for rfind\n\
                    src/macros.lt:2: find, not rewritten: no use of first! says what it is called on\n\
                    src/macros.lt:6: remove, not rewritten: the uses of out! call it on types that \
                    differ\n\
                    app: edition 2027 → 2028, 1 file rewritten\n";
    assert_eq!(report.stdout, expected, "{}", report.stderr);
    // The use on a list is an error in 2028, which the check after the move prints.
    assert_eq!(report.status, 1);
    assert!(report.stderr.contains("E0314"), "{}", report.stderr);
    assert_eq!(read(&dir, "src/macros.lt"), macros);
}

/// editions.migrate: a name that a quote writes is rewritten in the quote, by what the macro's uses
/// give it.
#[test]
fn a_quote_is_rewritten_where_it_is_written() {
    stilt_meta::install();
    let macros = "use std.meta\n\n\
                  pub macro first(text: meta.Expr, part: meta.Expr) -> meta.Expr {\n  \
                  quote { $text.find($part) else -1 }\n}\n\n\
                  pub macro size(text: meta.Expr) -> meta.Expr {\n  quote { $text.count(\"\") }\n}\n";
    let main = "meta use macros\n\nfn main() / io {\n  \
                print(\"{macros.first!(\"ab\", \"b\")}\")\n}\n";
    let (dir, report) = moved("quote", &[("src/macros.lt", macros), ("src/main.lt", main)]);
    let expected = "src/macros.lt:4: index_of, for find\n\
                    src/macros.lt:8: count, not rewritten: no use of size! says what it is called on\n\
                    app: edition 2027 → 2028, 1 file rewritten\n";
    assert_eq!(report, expected);
    assert_eq!(
        read(&dir, "src/macros.lt"),
        macros.replace(".find(", ".index_of(")
    );
}

/// A package of 2027 whose trait gives `str` and `List` methods that edition 2028 takes over.
const SEARCH: &str = "pub trait Indexed {\n  fn index_of(self, sub: str) -> i64\n  \
                      fn last_index_of(self, sub: str) -> str\n}\n\n\
                      impl Indexed for str {\n  \
                      fn index_of(self, sub: str) -> i64 { self.split(sub).len() - 1 }\n  \
                      fn last_index_of(self, sub: str) -> str { \"{self}{sub}\" }\n}\n\n\
                      pub trait Popping {\n  fn pop_at(inout self, i: i64) -> i64\n}\n\n\
                      impl<T> Popping for List<T> {\n  \
                      fn pop_at(inout self, i: i64) -> i64 {\n    self.clear()\n    i\n  }\n}\n";

/// editions.migrate and editions.added-methods: a call of a trait's method, whose name the edition
/// gives to a method of `std`, is written in the qualified form, so that it keeps its meaning.
#[test]
fn a_call_of_a_traits_method_is_qualified() {
    let main = "use search\n\nfn main() / io {\n  let line = \"a;b;c\"\n  var xs = [1, 2]\n  \
                print(\"{line.index_of(\";\")} {str.index_of(line, \"b\")}\")\n  \
                print(\"{line.last_index_of(\";\").index_of(\";\")} {xs.pop_at(7)} {xs}\")\n  \
                print(\"{[line].map(.index_of(\";\"))}\")\n}\n";
    let dir = package(
        "qualified",
        &[
            (
                "stilt.toml",
                "[package]\nname = \"app\"\n\n[dependencies]\nsearch = { path = \"search\" }\n",
            ),
            ("search/stilt.toml", "[package]\nname = \"search\"\n"),
            ("search/src/main.lt", SEARCH),
            ("src/main.lt", main),
        ],
    );
    let report = command(&dir);
    let expected = "src/main.lt:6: search.Indexed.index_of, for index_of\n\
                    src/main.lt:6: search.Indexed.index_of, for index_of\n\
                    src/main.lt:7: search.Indexed.last_index_of, for last_index_of\n\
                    src/main.lt:7: search.Indexed.index_of, for index_of\n\
                    src/main.lt:7: search.Popping.pop_at, for pop_at\n\
                    src/main.lt:8: index_of, not rewritten: call the trait's as \
                    `search.Indexed.index_of(…)`\n\
                    app: edition 2027 → 2028, 1 file rewritten\n";
    assert_eq!(report.stdout, expected, "{}", report.stderr);
    assert_eq!(report.status, 0, "{}", report.stderr);
    let new = "use search\n\nfn main() / io {\n  let line = \"a;b;c\"\n  var xs = [1, 2]\n  \
               print(\"{search.Indexed.index_of(line, \";\")} \
               {search.Indexed.index_of(line, \"b\")}\")\n  \
               print(\"{search.Indexed.index_of(search.Indexed.last_index_of(line, \";\"), \
               \";\")} {search.Popping.pop_at(inout xs, 7)} {xs}\")\n  \
               print(\"{[line].map(.index_of(\";\"))}\")\n}\n";
    assert_eq!(read(&dir, "src/main.lt"), new);
}

/// editions.migrate: uses in tests, in a doc comment's examples and in closures are rewritten, and
/// a function value as `str.find` is.
#[test]
fn uses_in_tests_examples_closures_and_values_are_rewritten() {
    let main = "/// Where `=` is.\n/// ex: at(\"a=b\".count(\"=\")) == 1\nfn at(n: i64) -> i64 { n }\n\n\
                fn main() / io {\n  let lines = [\"a=b\"]\n  \
                print(\"{lines.map(|l| str.find(l, \"=\"))} {lines.map(|l| l.rfind(\"=\"))}\")\n  \
                let find = str.find\n  print(\"{find(\"ab\", \"b\")} {at(1)}\")\n}\n\n\
                test \"a map\" {\n  var m = Map.new()\n  m[\"a\"] = 1\n  \
                m.extend(Map.from_entries([(\"b\", 2)]))\n  assert(m.len() == 2)\n}\n";
    let (dir, report) = moved("everywhere", &[("src/main.lt", main)]);
    let expected = "src/main.lt:2: count_of, for count\n\
                    src/main.lt:7: index_of, for find\n\
                    src/main.lt:7: last_index_of, for rfind\n\
                    src/main.lt:8: index_of, for find\n\
                    src/main.lt:15: merge, for extend\n\
                    app: edition 2027 → 2028, 1 file rewritten\n";
    assert_eq!(report, expected);
    let new = main
        .replace(".count(", ".count_of(")
        .replace("str.find", "str.index_of")
        .replace(".rfind(", ".last_index_of(")
        .replace(".extend(", ".merge(");
    assert_eq!(read(&dir, "src/main.lt"), new);
}

#[test]
fn an_old_name_is_e0314_in_2028_and_the_new_one_checks() {
    let manifest = "[package]\nname = \"app\"\nedition = \"2028\"\n";
    let dir = package(
        "e0314",
        &[
            ("stilt.toml", manifest),
            ("src/main.lt", "fn main() { let _ = \"ab\".find(\"b\") }\n"),
        ],
    );
    let report =
        crate::report::in_process(&dir, |db, program| crate::report::check(db, program, true));
    assert!(report.stdout.contains("\"E0314\""), "{}", report.stdout);
    assert!(
        report
            .stdout
            .contains("edition 2028 renames `str.find` to `index_of`"),
        "{}",
        report.stdout
    );
    std::fs::write(
        dir.join("src/main.lt"),
        "fn main() { let _ = \"ab\".index_of(\"b\") }\n",
    )
    .expect("the file");
    let report =
        crate::report::in_process(&dir, |db, program| crate::report::check(db, program, false));
    assert_eq!(report.status, 0, "{}", report.stderr);
}

#[test]
fn a_package_with_an_error_or_no_manifest_is_left_as_it_is() {
    let broken = "fn main() { let x: i64 = \"a\" }\n";
    let dir = package(
        "broken",
        &[
            ("stilt.toml", "[package]\nname = \"app\"\n"),
            ("src/main.lt", broken),
        ],
    );
    let report = command(&dir);
    assert_eq!(report.status, 1);
    assert_eq!(read(&dir, "stilt.toml"), "[package]\nname = \"app\"\n");
    let single = package("single", &[("main.lt", "fn main() {}\n")]);
    assert_eq!(command(&single.join("main.lt")).status, 2);
}
