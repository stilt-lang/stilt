//! Edits of what a program's running code relies on: those that start the program again
//! (run.starting-again), and those of a closure that the program holds (run.closures-across-edits).

use std::time::Duration;

use super::{Run, tail};

/// The main loop of a program that runs until it is stopped, which prints `line` every so often,
/// with the number of the line as `i`, after `first`.
fn forever(first: &str, line: &str) -> String {
    format!(
        "fn spin(k: i64) -> i64 {{\n  var i = 0\n  while i < k {{ i = i + 1 }}\n  i\n}}\n\n\
         fn main() / io {{\n  {first}\n  var n = 0\n  while true {{\n    if n % 2000 == 0 {{\n      \
         let i = n / 2000\n      print({line})\n    }}\n    let _ = spin(100)\n    n = n + 1\n  \
         }}\n}}\n"
    )
}

/// Runs `source`, makes `edits` once it has printed `before`, and checks that it then starts
/// again, printing `after` first, with a note that says that the edit `changed` something, and
/// that what it printed before stays.
#[track_caller]
fn starts_again(
    name: &str,
    source: &str,
    edits: &[(&str, &str)],
    [before, after]: [&str; 2],
    changed: &str,
) {
    let r = Run::start(name, source);
    r.wait("the first output", |out, _| {
        out.contains(&format!("{before} 2\n"))
    });
    r.edits(edits);
    r.wait("the new run", |out, _| {
        out.contains(&format!("{after} 2\n"))
    });
    let out = r.stdout();
    let (old, new) = out
        .split_once(&format!("{after} 0\n"))
        .expect("the new run's start");
    assert!(
        old.starts_with(&format!("{before} 0\n{before} 1\n")),
        "{out}"
    );
    assert!(!new.contains(before), "the old run stopped\n{}", tail(&out));
    let note = format!("stilt: the edit {changed}, so the program starts again\n");
    assert_eq!(r.stderr(), note);
}

#[test]
fn a_changed_signature_starts_the_program_again() {
    let source = "fn f(x: i64) -> str { \"old {x}\" }\n\n".to_owned() + &forever("", "f(i)");
    let edits = [
        (
            "(x: i64) -> str { \"old {x}\" }",
            "(x: str) -> str { \"new {x}\" }",
        ),
        ("f(i)", "f(\"{i}\")"),
    ];
    let changed = "changed the signature of `f`";
    starts_again("signature", &source, &edits, ["old", "new"], changed);

    let source = "fn f(x: str) -> str { \"old {x}\" }\n\n".to_owned() + &forever("", "f(\"{i}\")");
    let edits = [
        (
            "x: str) -> str { \"old {x}\" }",
            "x: List<List<i64>>) -> str { \"new {x[0][0]}\" }",
        ),
        ("f(\"{i}\")", "f([[i]])"),
    ];
    starts_again(
        "signature_of_lists",
        &source,
        &edits,
        ["old", "new"],
        changed,
    );
}

#[test]
fn a_body_that_starts_to_reflect_starts_the_program_again() {
    let source = "use std.meta\n\nfn f<T>(x: T, i: i64) -> str { \"old {i}\" }\n\n".to_owned()
        + &forever("", "f([i], i)");
    let edits = [("\"old {i}\"", "\"{T.name()} {i}\"")];
    let changed = "changed the type parameters that `f` reflects on or names";
    starts_again("reflects", &source, &edits, ["old", "List<i64>"], changed);
}

/// run.patches: an edit that changes no code which `hash` reaches is patched, and the program keeps
/// its map, even when the edit moves the `impl` and writes a comment in `hash`.
#[test]
fn an_edit_that_no_hash_reaches_is_patched() {
    let source = "type Key = { id: i64 }\n\n\
        fn mixed(n: i64) -> u64 { n.hash() }\n\n\
        impl Eq for Key {\n  fn eq(self, other: Key) -> bool { self.id == other.id }\n}\n\n\
        impl Hash for Key {\n  fn hash(self) -> u64 { mixed(self.id) }\n}\n\n\
        fn look(m: Map<Key, str>) -> str { \"old {m.get(Key { id: 3 }) else \"none\"}\" }\n\n"
        .to_owned()
        + &forever(
            "let m = Map.from_entries([(Key { id: 3 }, \"three\")])",
            "\"{look(m)} {i}\"",
        );
    let r = Run::start("no_hash", &source);
    r.wait("the first output", |out, _| out.contains("old three 2\n"));
    r.edits(&[
        ("\"old ", "\"new "),
        ("fn mixed", "// The hash of a key's number.\nfn mixed"),
        ("{ mixed(self", "{\n    // By its number.\n    mixed(self"),
    ]);
    r.wait("the new code", |out, _| out.contains("new three "));
    r.wait_patches(1);
    assert!(!r.stdout().contains("new three 0\n"), "{}", r.stdout());
    assert_eq!(r.stderr().lines().count(), 1, "{}", r.stderr());
}

#[test]
fn a_changed_hash_starts_the_program_again() {
    // The edit is of a function that `hash` calls. Without a new run, the map loses its key.
    let source = "type Key = { id: i64 }\n\n\
        fn mixed(n: i64) -> u64 { n.hash() }\n\n\
        impl Eq for Key {\n  fn eq(self, other: Key) -> bool { self.id == other.id }\n}\n\n\
        impl Hash for Key {\n  fn hash(self) -> u64 { mixed(self.id) }\n}\n\n\
        fn look(m: Map<Key, str>) -> str { m.get(Key { id: 3 }) else \"none\" }\n\n"
        .to_owned()
        + &forever(
            "let m = Map.from_entries([(Key { id: 3 }, \"three\")])",
            "\"old {look(m)} {i}\"",
        );
    let edits = [
        ("{ n.hash() }", "{ (n * 31 + 5).hash() }"),
        ("\"old ", "\"new "),
    ];
    let changed = "changed what `Hash` answers for `Key`";
    starts_again("hash", &source, &edits, ["old three", "new three"], changed);
}

#[test]
fn a_type_that_gains_an_order_starts_the_program_again() {
    // The heap was built with the structural order. Without a new run, its first element stays.
    let task = "type Task = { p: i64 }\n\n";
    let source = "use std.collections\n\n".to_owned()
        + task
        + "fn top(h: collections.Heap<Task>) -> i64 { (h.peek() else Task { p: 0 }).p }\n\n"
        + &forever(
            "let h = collections.Heap.from_list([Task { p: 2 }, Task { p: 7 }])",
            "\"old {top(h)} {i}\"",
        );
    let ordered = task.to_owned()
        + "impl Ord for Task {\n  fn compare(self, other: Task) -> Ordering { Ord.compare(other.p, self.p) }\n}\n\n";
    let edits = [(task, ordered.as_str()), ("\"old ", "\"new ")];
    let changed = "changed what `Ord` answers for `Task`";
    starts_again("order", &source, &edits, ["old 2", "new 7"], changed);
}

/// A program that holds a closure of `make`'s and prints what it gives, beside what a new one gives.
fn closures() -> String {
    "fn make(n: i64) -> fn() -> i64 {\n  let all = [n, n]\n  || n\n}\n\n".to_owned()
        + &forever("let held = make(5)", "\"{held()} {make(7)()} {i}\"")
}

/// Runs [`closures`] and makes an edit of the closure's body, `|| n`, and gives the line that the
/// program prints then, without its number, once it goes on from where it was.
fn closures_after(name: &str, body: &str) -> String {
    let r = Run::start(name, &closures());
    r.wait("the first output", |out, _| out.contains("5 7 2\n"));
    r.edit("|| n", body);
    let edited = |out: &str| out.lines().position(|l| !l.starts_with("5 7 "));
    r.wait("the new code", |out, _| {
        edited(out).is_some_and(|i| out.lines().count() > i + 1)
    });
    let out = r.stdout();
    let first = edited(&out).expect("a line of the new code");
    let line = out.lines().nth(first).expect("the line");
    let (shown, number) = line.rsplit_once(' ').expect("its number");
    assert_eq!(
        number,
        first.to_string(),
        "the program goes on\n{}",
        tail(&out)
    );
    assert_eq!(r.stderr().matches("stilt: ").count(), 1, "{}", r.stderr());
    assert_eq!(r.patches().len(), 1, "{}", r.stderr());
    shown.to_owned()
}

#[test]
fn a_closure_takes_its_new_code_while_it_captures_what_it_did() {
    assert_eq!(closures_after("same_captures", "|| n * 10"), "50 70");
}

#[test]
fn a_closure_that_captures_something_else_keeps_its_code() {
    let all = "|| all.len() + all[0]";
    assert_eq!(closures_after("other_captures", all), "5 9");
}

/// A program that writes no newline before it waits, longer than a test does.
const UNENDED: &str = "use std.clock\nuse std.io\n\nfn word(n: i64) -> str { \"one\" }\n\nfn main() / io {\n  print(\"start\")\n  io.write(word(1))\n  clock.sleep_ms(60000)\n}\n";

#[test]
fn a_program_that_starts_again_keeps_the_line_it_had_begun() {
    let r = Run::start("unended", UNENDED);
    r.wait("the first output", |out, _| out.contains("start"));
    // Let the program reach its wait, in which it stops at no poll.
    std::thread::sleep(Duration::from_millis(500));
    r.edits(&[
        (
            "word(n: i64) -> str { \"one\" }",
            "word(n: str) -> str { n }",
        ),
        ("word(1)", "word(\"two\\n\")"),
    ]);
    r.wait("the new run", |out, _| out.contains("two"));
    assert_eq!(r.stdout(), "start\nonestart\ntwo\n", "{}", r.stderr());
    assert!(
        r.stderr()
            .contains("the edit changed the signature of `word`"),
        "{}",
        r.stderr()
    );
}
