//! The order in which `stilt check` lists diagnostics (errors.order), which the suite never
//! compares. The reference interpreter's tests are the same, in
//! `interpreter/test/test_cause_order.ml`.

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The file, line and code of each diagnostic of a program of these files, in the order in which
/// `stilt check --json` lists them.
fn listed(name: &str, files: &[(&str, &str)]) -> Vec<String> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("diagnostic_order")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the directory can be made");
    for (file, text) in files {
        fs::write(dir.join(file), text).expect("the program can be written");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_stilt"))
        .args(["check", "--json"])
        .arg(&dir)
        .output()
        .expect("stilt runs");
    common::stop_engine(&dir, Path::new("."));
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("the report is JSON");
    (report["diagnostics"].as_array().expect("a list").iter())
        .map(|d| {
            let text = |key: &str| d[key].as_str().expect("a string").to_owned();
            format!("{}:{} {}", text("file"), d["line"], text("code"))
        })
        .collect()
}

#[test]
fn a_declaration_comes_before_the_code_of_another_file_that_names_it() {
    let main = "use numbers\n\n\
                test \"doubles\" { assert numbers.double(2) == missing_a }\n\n\
                test \"alone\" { assert missing_b }\n";
    let numbers = "pub fn double(n: i64) -> i64 { n * missing_c }\n";
    let found = listed("files", &[("main.lt", main), ("numbers.lt", numbers)]);
    let expected = ["numbers.lt:1 E0211", "main.lt:3 E0211", "main.lt:5 E0211"];
    assert_eq!(found, expected);
}

#[test]
fn a_chain_of_uses_is_listed_from_its_end() {
    let main = "test \"first\" { assert first(1) == missing_a }\n\
                fn first(n: i64) -> i64 { second(n) + missing_b }\n\
                fn second(n: i64) -> i64 { n + missing_c }\n";
    let found = listed("chain", &[("main.lt", main)]);
    let expected = ["main.lt:3 E0211", "main.lt:2 E0211", "main.lt:1 E0211"];
    assert_eq!(found, expected);
}

#[test]
fn of_the_declarations_of_a_cycle_the_first_comes_last() {
    let main = "fn even(n: i64) -> bool { odd(n - missing_a) }\n\
                fn odd(n: i64) -> bool { even(n - missing_b) }\n\
                fn alone() -> i64 { missing_c }\n";
    let found = listed("cycle", &[("main.lt", main)]);
    let expected = ["main.lt:2 E0211", "main.lt:1 E0211", "main.lt:3 E0211"];
    assert_eq!(found, expected);
}

#[test]
fn a_member_is_a_declaration_and_its_doc_comments_are_apart() {
    let main = "type Box = { n: i64 }\n\n\
                impl Box {\n\
                \x20 fn twice(self) -> i64 { self.once() + missing_a }\n\n\
                \x20 /// ex: Box { n: 1 }.twice() == missing_b\n\
                \x20 fn once(self) -> i64 { self.n + missing_c }\n\
                }\n";
    let found = listed("members", &[("main.lt", main)]);
    let expected = ["main.lt:7 E0211", "main.lt:4 E0211", "main.lt:6 E0211"];
    assert_eq!(found, expected);
}
