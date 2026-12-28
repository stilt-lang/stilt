//! Foreign functions of a target whose executables load no library (c.linked-functions): one that
//! the target's C library lacks ends the program at its call, for x86-64 Linux and for WebAssembly,
//! and on WebAssembly a call passes the types of the C function itself. The modules run under the
//! wasmtime that `just toolchain` fetches. A Linux executable is only built, since a test runs on
//! any host.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod common;

/// Builds the program at `path` for `target` into `out`, with `args`, and gives what it wrote on
/// stderr. The build succeeds, whatever it says of the C functions.
fn build(path: &Path, target: &str, out: &Path, args: &[&str]) -> String {
    let dir = if path.is_dir() {
        path
    } else {
        path.parent().expect("a directory")
    };
    let built = Command::new(env!("CARGO_BIN_EXE_stilt"))
        .current_dir(dir)
        .args(["build", "--target", target])
        .args(args)
        .arg("-o")
        .arg(out)
        .arg(path)
        .env("STILT_HOME", dir.join("home"))
        .env_remove("STILT_CC")
        .output()
        .expect("stilt runs");
    common::stop_engine(dir, path);
    assert!(built.status.success(), "{built:?}");
    assert!(out.exists(), "{built:?}");
    String::from_utf8(built.stderr).expect("the build writes UTF-8")
}

/// The lines of `stderr` about C functions, each without the path before the file's name.
fn notes(stderr: &str) -> Vec<String> {
    (stderr.lines())
        .filter(|line| line.contains("ends the program"))
        .map(|line| {
            let line = line.strip_prefix("stilt: ").expect("a line of stilt");
            let (path, rest) = line.split_once(':').expect("a place");
            let file = Path::new(path).file_name().expect("a file");
            format!("{}:{rest}", file.to_string_lossy())
        })
        .collect()
}

/// Runs `module` under wasmtime with `args`.
fn run(module: &Path, args: &[&str]) -> Output {
    let wasmtime =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/wasm-tools/wasmtime/wasmtime");
    Command::new(wasmtime)
        .args(["run", "-W", "timeout=30s"])
        .arg(module)
        .args(args)
        .output()
        .expect("wasmtime runs")
}

/// Checks that `module`, run with `args`, prints `printed` and ends with `fatal`, or with status 0
/// when there is none. What wasmtime says of the trap that ends the module follows its last line.
fn ends(module: &Path, args: &[&str], printed: &str, fatal: Option<&str>) {
    let ran = run(module, args);
    assert_eq!(common::stdout(&ran), printed, "{ran:?}");
    let stderr = common::stderr(&ran);
    if let Some(reason) = fatal {
        assert_eq!(ran.status.code(), Some(134), "{ran:?}");
        assert!(
            stderr.starts_with(&format!("fatal: {reason}\n")),
            "{stderr}"
        );
    } else {
        assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        assert_eq!(stderr, "");
    }
}

/// A program whose `main` calls the foreign function that `declared` declares, as `call`, when it
/// is given an argument.
fn calling(name: &str, declared: &str, call: &str) -> PathBuf {
    let source = format!(
        "use std.c\nuse std.cli\n\n{declared}\n\nfn main() / io {{\n  print(\"before\")\n  \
         if cli.args().len() > 0 {{\n    let n = unsafe because \"a test\" {{ {call} }}\n    \
         print(\"{{n}}\")\n  }}\n  print(\"after\")\n}}\n"
    );
    common::file("linked", name, &source)
}

const ABSENT: &str = "extern fn no_such_function(n: i32) -> i32";

/// What a build for `target` says of [`ABSENT`], the fourth line of its program.
fn absent(target: &str) -> Vec<String> {
    vec![format!(
        "main.lt:4:11: {target} has no C function `no_such_function`, so its call ends the program"
    )]
}

/// A function that WebAssembly's C library lacks ends the program at the call, and a run that
/// doesn't reach the call goes on.
#[test]
fn a_missing_function_ends_a_module_at_its_call() {
    let path = calling("missing", ABSENT, "no_such_function(1)");
    let module = path.with_extension("wasm");
    for args in [&[][..], &["--release"]] {
        let said = build(&path, "wasm32-wasip1", &module, args);
        assert_eq!(notes(&said), absent("wasm32-wasip1"));
        ends(&module, &[], "before\nafter\n", None);
        let fatal = Some("no C function no_such_function");
        ends(&module, &["reach"], "before\n", fatal);
    }
}

/// A program that calls a function which musl lacks builds for x86-64 Linux, by Cranelift and
/// through C, and each build names the function.
#[test]
fn a_missing_function_is_named_by_a_linux_build() {
    let path = calling("linux", ABSENT, "no_such_function(1)");
    let out = path.with_extension("linux");
    for args in [&[][..], &["--release"]] {
        let said = build(&path, "x86_64-linux", &out, args);
        assert_eq!(notes(&said), absent("x86_64-linux"));
    }
}

/// `environ` is a variable of the C library, and no function.
#[test]
fn a_variable_of_the_c_library_is_no_function() {
    let path = calling("variable", "extern fn environ() -> i32", "environ()");
    let module = path.with_extension("wasm");
    let said = build(&path, "wasm32-wasip1", &module, &[]);
    assert!(said.contains("wasm32-wasip1 has no C function `environ`"));
    ends(
        &module,
        &["reach"],
        "before\n",
        Some("no C function environ"),
    );
    let out = path.with_extension("linux");
    let said = build(&path, "x86_64-linux", &out, &[]);
    assert!(said.contains("x86_64-linux has no C function `environ`"));
}

/// An argument or a result whose WebAssembly type isn't the function's ends the program at the
/// call. `size_t` has 32 bits there, so `strlen` gives no `u64` and `malloc` takes none.
#[test]
fn a_function_of_other_types_ends_a_module_at_its_call() {
    for (name, declared, call, types) in [
        (
            "strlen",
            "extern fn strlen(s: c.Str) -> u64",
            "\"hello\".with_c_str(|s| strlen(s))",
            "(i32) -> i32 on wasm32-wasip1, and is declared (i32) -> i64",
        ),
        (
            "malloc",
            "extern fn malloc(n: u64) -> c.Ptr<u8>",
            "malloc(8).is_null()",
            "(i32) -> i32 on wasm32-wasip1, and is declared (i64) -> i32",
        ),
        (
            "abs",
            "extern fn abs(n: f64) -> i32",
            "abs(-3.0)",
            "(i32) -> i32 on wasm32-wasip1, and is declared (f64) -> i32",
        ),
    ] {
        let path = calling(name, declared, call);
        let module = path.with_extension("wasm");
        let said = build(&path, "wasm32-wasip1", &module, &[]);
        let expected = format!(
            "main.lt:4:11: the C function `{name}` is {types}, so its call ends the program"
        );
        assert_eq!(notes(&said), [expected]);
        ends(&module, &[], "before\nafter\n", None);
        let fatal = format!("the C function {name} has other types");
        ends(&module, &["reach"], "before\n", Some(&fatal));
    }
}

/// A module that declares C functions as WebAssembly's C library has them, and prints what they
/// give.
const EXACT: &str = "use std.c

extern fn abs(n: i32) -> i32
extern fn fcntl(fd: i32, command: i32, rest: c.Ptr<()>) -> i32
extern fn labs(n: i32) -> i32
extern fn snprintf(to: c.Ptr<u8>, size: u32, format: c.Str, rest: c.Ptr<()>) -> i32
extern fn srand(seed: u32)
extern fn toupper(letter: i32) -> i32

pub fn go() / io {
  let flags = unsafe because \"F_GETFL reads no third argument\" { fcntl(1, 3, c.null()) }
  let written = unsafe because \"nothing is written\" {
    \"four\".with_c_str(|s| snprintf(c.null(), 0, s, c.null()))
  }
  unsafe because \"it takes any seed\" { srand(1) }
  let (x, y, z) = unsafe because \"they take any number\" { (abs(-3), labs(-5), toupper(97)) }
  print(\"exact {x} {flags >= 0} {y} {written} {z}\")
}
";

/// What [`EXACT`] prints.
const EXACTLY: &str = "exact 3 true 5 4 65\n";

/// A module that declares the same functions with a parameter more, a parameter fewer, no result, a
/// result that C doesn't give, and narrower integers.
const OTHER: &str = "use std.c

extern fn abs(n: i32, more: f64) -> i32
extern fn fcntl(fd: i32, command: i32) -> i32
extern fn labs(n: i32)
extern fn snprintf(to: c.Ptr<u8>, size: u32, format: c.Str) -> i32
extern fn srand(seed: u32) -> i32
extern fn toupper(letter: u8) -> u8

pub fn go() / io {
  let flags = unsafe because \"F_GETFL reads no third argument\" { fcntl(1, 3) }
  let written = unsafe because \"nothing is written\" {
    \"four\".with_c_str(|s| snprintf(c.null(), 0, s))
  }
  unsafe because \"it takes any number\" { labs(-5) }
  let (x, y, z) = unsafe because \"they take any number\" { (abs(-4, 1.5), srand(2), toupper(97)) }
  print(\"other {x} {flags >= 0} {y} {written} {z}\")
}
";

/// What [`OTHER`] prints: `abs` gets its one argument, `fcntl` and `snprintf` get `0` for the
/// parameter that the declaration lacks, and `srand`, which gives no result, gives `0`.
const OTHERWISE: &str = "other 4 true 0 4 65\n";

/// A program whose `main` calls `go` of the modules `first` and `second`.
fn both(name: &str, first: &str, second: &str) -> PathBuf {
    let main = "use first\nuse second\n\nfn main() / io {\n  first.go()\n  second.go()\n}\n";
    let files = [
        ("main.lt", main),
        ("first.lt", first),
        ("second.lt", second),
    ];
    common::project("linked", name, &files)
}

/// A call passes what the declaration and the function both have, and `0` for what only the
/// function has, whichever other declarations there are and whatever their order.
#[test]
fn a_call_passes_what_both_have_whatever_else_declares_the_function() {
    for (name, modules, printed) in [
        ("exact-first", [EXACT, OTHER], [EXACTLY, OTHERWISE]),
        ("other-first", [OTHER, EXACT], [OTHERWISE, EXACTLY]),
        ("other-alone", [OTHER, OTHER], [OTHERWISE, OTHERWISE]),
    ] {
        let dir = both(name, modules[0], modules[1]);
        let module = dir.join("program.wasm");
        for args in [&[][..], &["--release"]] {
            let said = build(&dir, "wasm32-wasip1", &module, args);
            assert_eq!(notes(&said), Vec::<String>::new());
            ends(&module, &[], &printed.concat(), None);
        }
    }
}

/// A module whose `strlen` gives a `u64`, which it calls when the program has an argument.
const WIDE: &str = "use std.c
use std.cli

extern fn strlen(s: c.Str) -> u64

pub fn go() / io {
  if cli.args().len() > 0 {
    let n = unsafe because \"with_c_str ends s with a NUL\" { \"hello\".with_c_str(|s| strlen(s)) }
    print(\"wide {n}\")
  }
}
";

/// A module whose `strlen` gives a `u32`, as WebAssembly's does.
const NARROW: &str = "use std.c

extern fn strlen(s: c.Str) -> u32

pub fn go() / io {
  let n = unsafe because \"with_c_str ends s with a NUL\" { \"hello\".with_c_str(|s| strlen(s)) }
  print(\"narrow {n}\")
}
";

/// A declaration with other types changes no call of another declaration of the function, and only
/// its own call ends the program.
#[test]
fn a_declaration_of_other_types_ends_only_its_own_calls() {
    for (name, modules, file, reached) in [
        ("narrow-first", [NARROW, WIDE], "second.lt", "narrow 5\n"),
        ("wide-first", [WIDE, NARROW], "first.lt", ""),
    ] {
        let dir = both(name, modules[0], modules[1]);
        let module = dir.join("program.wasm");
        for args in [&[][..], &["--release"]] {
            let said = notes(&build(&dir, "wasm32-wasip1", &module, args));
            assert_eq!(said.len(), 1, "{said:?}");
            assert!(said[0].starts_with(&format!("{file}:4:11: the C function `strlen`")));
            ends(&module, &[], "narrow 5\n", None);
            let fatal = Some("the C function strlen has other types");
            ends(&module, &["reach"], reached, fatal);
        }
    }
}
