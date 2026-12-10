//! `stilt build --lib --shared` (c.shared-library): two shared libraries loaded by one C
//! program, one of them replaced between two runs without linking the program again, the names
//! each exports, and the two refusals. The C programs are compiled by the system's `cc`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod common;

use common::library::{run, shared};

/// The shared library's file name on this host.
fn file(name: &str) -> String {
    if cfg!(target_os = "macos") {
        format!("lib{name}.dylib")
    } else {
        format!("lib{name}.so")
    }
}

/// Writes the program `dir/NAME` that exports `source`, and builds its shared library.
fn build(dir: &Path, name: &str, source: &str) {
    let program = dir.join(name);
    fs::create_dir_all(&program).expect("a program directory");
    fs::write(program.join("main.lt"), source).expect("a program");
    let built = shared(&program, dir, name, false);
    assert!(built.status.success(), "{built:?}");
}

/// Compiles `source` against the shared libraries `names` of `dir/out`, found there at run time.
fn link(dir: &Path, source: &str, names: &[&str]) -> Output {
    let c = dir.join("use.c");
    fs::write(&c, source).expect("the C program can be written");
    let out = dir.join("out");
    let mut command = Command::new("cc");
    command
        .arg("-o")
        .arg(dir.join("use"))
        .arg(&c)
        .arg("-I")
        .arg(&out);
    for name in names {
        command.arg(out.join(file(name)));
    }
    command.arg(format!("-Wl,-rpath,{}", out.display()));
    command.output().expect("cc runs")
}

const USE_C: &str = "#include <stdio.h>\n#include \"left.h\"\n#include \"right.h\"\n\nint main(void) {\n  printf(\"%lld\\n\", (long long)(left() + right()));\n  return 0;\n}\n";

#[test]
fn two_shared_libraries_load_into_one_c_program_and_one_is_replaced_between_runs() {
    let dir: PathBuf = common::directory("shared", "two");
    build(&dir, "left", "pub extern fn left() -> i64 {\n  10\n}\n");
    build(&dir, "right", "pub extern fn right() -> i64 {\n  1\n}\n");
    let linked = link(&dir, USE_C, &["left", "right"]);
    assert!(linked.status.success(), "{linked:?}");
    let ran = run(&dir.join("use"));
    assert_eq!(common::stdout(&ran), "11\n", "{ran:?}");
    build(&dir, "right", "pub extern fn right() -> i64 {\n  2\n}\n");
    let ran = run(&dir.join("use"));
    assert_eq!(common::stdout(&ran), "12\n", "{ran:?}");
}

#[test]
fn a_shared_library_exports_its_exported_functions_alone() {
    let dir: PathBuf = common::directory("shared", "exports");
    build(
        &dir,
        "only",
        "pub extern fn only_one() -> i64 {\n  helper()\n}\n\nfn helper() -> i64 {\n  1\n}\n",
    );
    let path = dir.join("out").join(file("only"));
    let listed = if cfg!(target_os = "macos") {
        Command::new("nm").arg("-gU").arg(&path).output()
    } else {
        Command::new("nm")
            .args(["-D", "--defined-only"])
            .arg(&path)
            .output()
    }
    .expect("nm runs");
    let names: Vec<String> = (common::stdout(&listed).lines())
        .filter_map(|l| l.split_whitespace().last().map(str::to_owned))
        .collect();
    let expected = if cfg!(target_os = "macos") {
        "_only_one"
    } else {
        "only_one"
    };
    assert_eq!(names, [expected], "{listed:?}");
}

#[test]
fn shared_needs_lib_and_a_target_that_loads_libraries() {
    let alone = common::stilt(&["build", "--shared", "."], None);
    assert_eq!(alone.status.code(), Some(2), "{alone:?}");
    assert!(
        common::stderr(&alone).contains("`--shared` writes a library, so it needs `--lib PATH`")
    );
    let wasm = common::stilt(
        &[
            "build",
            "--lib",
            "--shared",
            "--target",
            "wasm32-wasip1",
            ".",
        ],
        None,
    );
    assert_eq!(wasm.status.code(), Some(2), "{wasm:?}");
    assert!(common::stderr(&wasm).contains("a `wasm32-wasip1` module loads no library"));
}

#[test]
fn two_release_shared_libraries_of_a_program_are_the_same_bytes() {
    let source = "pub extern fn twice(n: i64) -> i64 {\n  n * 2\n}\n";
    let bytes = |group: &str| {
        let dir: PathBuf = common::directory("shared", group);
        let program = dir.join("same");
        fs::create_dir_all(&program).expect("a program directory");
        fs::write(program.join("main.lt"), source).expect("a program");
        let built = shared(&program, &dir, "same", true);
        assert!(built.status.success(), "{built:?}");
        fs::read(dir.join("out").join(file("same"))).expect("the library reads")
    };
    assert!(
        bytes("first") == bytes("second"),
        "the two libraries differ"
    );
}
