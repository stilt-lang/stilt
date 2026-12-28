//! `stilt new`: a program and a library that check, run and pass their tests as they are
//! written, and the names and places it refuses.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// An empty directory of its own for the test `name`.
fn place(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stilt-new-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the directory");
    dir
}

fn stilt(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stilt"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("stilt runs")
}

fn text(out: &[u8]) -> String {
    String::from_utf8_lossy(out).into_owned()
}

#[test]
fn a_new_program_checks_runs_and_passes_its_tests() {
    let dir = place("program");
    let made = stilt(&dir, &["new", "greeter"]);
    assert!(made.status.success(), "{}", text(&made.stderr));
    assert!(
        text(&made.stdout).contains("stilt run"),
        "{}",
        text(&made.stdout)
    );
    let package = dir.join("greeter");
    let manifest = std::fs::read_to_string(package.join("stilt.toml")).expect("a manifest");
    assert_eq!(
        manifest,
        "[package]\nname = \"greeter\"\nedition = \"2027\"\n"
    );
    let checked = stilt(&package, &["check"]);
    assert!(checked.status.success(), "{}", text(&checked.stderr));
    let ran = stilt(&package, &["run"]);
    assert_eq!(text(&ran.stdout), "Hello, greeter!\n");
    let tested = stilt(&package, &["test"]);
    assert!(tested.status.success(), "{}", text(&tested.stdout));
}

#[test]
fn a_new_library_checks_and_passes_its_tests_and_examples() {
    let dir = place("library");
    let made = stilt(&dir, &["new", "--lib", "sums"]);
    assert!(made.status.success(), "{}", text(&made.stderr));
    let package = dir.join("sums");
    let checked = stilt(&package, &["check"]);
    assert!(checked.status.success(), "{}", text(&checked.stderr));
    let tested = stilt(&package, &["test", "--json"]);
    assert!(tested.status.success(), "{}", text(&tested.stdout));
    let report: serde_json::Value = serde_json::from_slice(&tested.stdout).expect("JSON");
    let tests = report["tests"].as_array().expect("tests");
    assert_eq!(tests.len(), 2, "a test and an example: {report}");
}

#[test]
fn a_bad_name_or_a_full_directory_is_refused() {
    let dir = place("refused");
    for name in ["Greeter", "fn", "main", "std", "two-words"] {
        let made = stilt(&dir, &["new", name]);
        assert_eq!(made.status.code(), Some(2), "{name}");
        assert!(!dir.join(name).exists(), "{name}");
    }
    std::fs::create_dir_all(dir.join("taken")).expect("the directory");
    std::fs::write(dir.join("taken/notes.txt"), "mine").expect("a file");
    let made = stilt(&dir, &["new", "taken"]);
    assert_eq!(made.status.code(), Some(2));
    assert!(
        text(&made.stderr).contains("isn't empty"),
        "{}",
        text(&made.stderr)
    );
    assert_eq!(
        std::fs::read_to_string(dir.join("taken/notes.txt")).expect("the file"),
        "mine"
    );
}

/// The directory of the headers that the tests read.
fn headers() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/headers")
}

/// The module of the package `name` in `dir`.
fn module(dir: &Path, name: &str) -> String {
    std::fs::read_to_string(dir.join(name).join("src/main.lt")).expect("a module")
}

/// A header with one declaration of each kind gives the module that c.header-files,
/// c.header-declarations and c.header-names say, and the package holds what
/// c.package-from-header does.
#[test]
fn a_header_gives_a_package_of_its_declarations() {
    let dir = place("kinds");
    let header = headers().join("kinds/kinds.h");
    let header = header.to_str().expect("a path");
    let args = ["new", "kinds", "--header", header, "--link", "c"];
    let made = stilt(&dir, &[&args[..], &["--link", "kinds-1.0"]].concat());
    assert!(made.status.success(), "{}", text(&made.stderr));
    let (arch, os) = (std::env::consts::ARCH, std::env::consts::OS);
    // C leaves the sign of `char` to the target, and it has none on Linux for ARM.
    let char = if (arch, os) == ("aarch64", "linux") {
        "u8"
    } else {
        "i8"
    };
    let expected = std::fs::read_to_string(headers().join("kinds/kinds.lt")).expect("the module");
    let expected = expected
        .replace("HOST", &format!("{arch}-{os}"))
        .replace("CHAR", char);
    same(&module(&dir, "kinds"), &expected);
    let package = dir.join("kinds");
    assert_eq!(
        std::fs::read_to_string(package.join("stilt.toml")).expect("a manifest"),
        "[package]\nname = \"kinds\"\nedition = \"2027\"\nlink = [\"c\", \"kinds-1.0\"]\n"
    );
    let again = stilt(&dir, &["new", "again/kinds", "--header", header]);
    assert!(again.status.success(), "{}", text(&again.stderr));
    same(&module(&dir, "again/kinds"), &expected);
    // Its module is formatted, and its doc comments hold no example that would run.
    let checked = stilt(&dir, &["check", "again/kinds"]);
    assert!(checked.status.success(), "{}", text(&checked.stdout));
    let tested = stilt(&dir, &["test", "again/kinds", "--json"]);
    let report: serde_json::Value = serde_json::from_slice(&tested.stdout).expect("JSON");
    assert_eq!(report["tests"], serde_json::json!([]), "{report}");
}

/// Compares two texts, and shows the first line where they differ.
fn same(found: &str, expected: &str) {
    let lines = found.lines().zip(expected.lines()).enumerate();
    for (at, (found, expected)) in lines {
        assert_eq!(found, expected, "line {}", at + 1);
    }
    assert_eq!(found, expected);
}

/// zlib 1.3.1's own header, which tests/headers/zlib holds as it is published, with its notice.
#[test]
fn a_package_of_zlib_checks() {
    let dir = place("zlib");
    let header = headers().join("zlib/zlib.h");
    let header = header.to_str().expect("a path");
    let made = stilt(&dir, &["new", "zlib", "--header", header]);
    assert!(made.status.success(), "{}", text(&made.stderr));
    let module = module(&dir, "zlib");
    for declared in [
        "pub const Z_DATA_ERROR: i32 = -3\n",
        "pub extern fn zlib_version() -> c.Str = \"zlibVersion\"\n",
        "pub extern fn crc32(crc: u64, buf: c.Ptr<u8>, len: u32) -> u64\n",
        "/// In C, the result points at `const` values.\npub extern fn get_crc_table() -> c.Ptr<u32>\n",
        "// - `inflateBack` takes a callback.\n",
        "// - `gzprintf` takes a variable number of arguments.\n",
    ] {
        assert!(module.contains(declared), "no {declared} in {module}");
    }
    let checked = stilt(&dir, &["check", "zlib"]);
    assert!(checked.status.success(), "{}", text(&checked.stdout));
}

/// A header that `#include <…>` finds is named so. It counts alone when its directory is one that
/// is searched, which many libraries share, and with its directory otherwise (c.header-files).
#[test]
fn a_header_is_found_by_name() {
    let dir = place("named");
    std::fs::create_dir_all(dir.join("include/library")).expect("the directory");
    for (name, header) in [
        ("alone.h", "#include \"beside.h\"\nint alone(void);\n"),
        ("beside.h", "#define BESIDE 1\nint beside(void);\n"),
        (
            "library/api.h",
            "#include \"part.h\"\n#include <beside.h>\nint api(void);\n",
        ),
        ("library/part.h", "int part(void);\n"),
    ] {
        std::fs::write(dir.join("include").join(name), header).expect("a header");
    }
    for (package, header, functions) in [
        ("alone", "alone.h", &["alone"][..]),
        ("library", "library/api.h", &["part", "api"]),
    ] {
        let made = Command::new(env!("CARGO_BIN_EXE_stilt"))
            .args(["new", package, "--header", header])
            .current_dir(&dir)
            .env("CPATH", dir.join("include"))
            .output()
            .expect("stilt runs");
        assert!(made.status.success(), "{}", text(&made.stderr));
        let (arch, os) = (std::env::consts::ARCH, std::env::consts::OS);
        let declared = |name: &&str| format!("pub extern fn {name}() -> i32\n");
        let expected = format!(
            "// The declarations of <{header}> for {arch}-{os}, written by `stilt new`.\n\n{}",
            functions.iter().map(declared).collect::<String>()
        );
        same(&module(&dir, package), &expected);
    }
}

/// A header of the author's own that defines a macro and includes C's headers before the library's
/// stands for the library's alone (c.header-files).
#[test]
fn a_header_of_the_authors_own_stands_for_the_librarys() {
    let dir = place("own");
    std::fs::create_dir_all(dir.join("library")).expect("the directory");
    let library = "#ifndef UNITS\n#error \"define UNITS\"\n#endif\n\
        size_t api(const char *text);\n";
    std::fs::write(dir.join("library/api.h"), library).expect("a header");
    let own = "#define UNITS 8\n#include <stdio.h>\n#include <string.h>\n\
        #include \"library/api.h\"\n";
    std::fs::write(dir.join("own.h"), own).expect("a header");
    let made = stilt(&dir, &["new", "own", "--header", "own.h"]);
    assert!(made.status.success(), "{}", text(&made.stderr));
    let (arch, os) = (std::env::consts::ARCH, std::env::consts::OS);
    same(
        &module(&dir, "own"),
        &format!(
            "// The declarations of own.h for {arch}-{os}, written by `stilt new`.\n\n\
             use std.c\n\npub const UNITS: i32 = 8\n\n\
             pub extern fn api(text: c.Str) -> u64\n"
        ),
    );
}

/// The headers that come with a C compiler are there, beside those of the C library.
#[test]
fn a_header_includes_those_of_a_c_compiler() {
    let dir = place("carried");
    let header = "#include <float.h>\n#include <iso646.h>\n#include <limits.h>\n\
        #include <stdalign.h>\n#include <stdarg.h>\n#include <stdatomic.h>\n\
        #include <stdbool.h>\n#include <stddef.h>\n#include <stdnoreturn.h>\n#include <stdint.h>\n\
        #define MOST INT_MAX\n#define DIGITS DBL_DIG\n#define NEEDS alignof(int)\n\
        #define SOME (true and not false)\n\
        noreturn bool stop(size_t size, uint8_t byte, wchar_t *text);\n\
        static inline int next(atomic_int *at) { return atomic_fetch_add(at, 1); }\n\
        void count(atomic_int *at);\n\
        void list(va_list all);\n";
    std::fs::write(dir.join("carried.h"), header).expect("a header");
    let made = stilt(&dir, &["new", "carried", "--header", "carried.h"]);
    assert!(made.status.success(), "{}", text(&made.stderr));
    let module = module(&dir, "carried");
    let (_, declared) = module.split_once("\n\n").expect("a first line");
    let wide = if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
        "u32"
    } else {
        "i32"
    };
    same(
        declared,
        &format!(
            "use std.c\n\npub const MOST: i32 = 2147483647\npub const DIGITS: i32 = 15\n\
             pub const NEEDS: u64 = 4\npub const SOME: i32 = 1\n\n\
             pub extern fn stop(size: u64, byte: u8, text: c.Ptr<{wide}>) -> bool\n\n\
             // Left out:\n\
             // - `next` is an inline function, which no library holds.\n\
             // - `count` takes the type `atomic_int *`, which Stilt doesn't have.\n\
             // - `list` takes the type `va_list`, which Stilt doesn't have.\n"
        ),
    );
}

/// Each header that no package comes from: the command says why, ends with status 2, and writes
/// nothing.
#[test]
fn a_header_that_clang_cannot_read_is_refused() {
    let dir = place("no-header");
    std::fs::create_dir_all(dir.join("parts")).expect("the directory");
    std::fs::write(dir.join("png.h"), "#include \"parts/conf.h\"\n").expect("a header");
    std::fs::write(dir.join("parts/conf.h"), "\n#include <zmissing.h>\n").expect("a header");
    std::fs::write(dir.join("bad.h"), "int f(void);\nint g(unknown x);\n").expect("a header");
    let refused = |args: &[&str], said: &[&str]| {
        let made = stilt(&dir, &[&["new", "made"], args].concat());
        let stderr = text(&made.stderr);
        assert_eq!(made.status.code(), Some(2), "{stderr}");
        for said in said {
            assert!(stderr.contains(said), "no {said} in {stderr}");
        }
        assert!(!dir.join("made").exists(), "{stderr}");
    };
    refused(
        &["--header", "stilt_missing.h"],
        &[
            "stilt: no header `stilt_missing.h` in the C include directories of this machine\n",
            "\n  Give its path: `stilt new made --header path/to/stilt_missing.h`\n",
        ],
    );
    refused(
        &["--header", "./parts/missing.h"],
        &["stilt: no header at ", "/parts/missing.h\n"],
    );
    refused(
        &["--header", "png.h"],
        &[
            "stilt: `png.h` isn't C that clang accepts:\n  parts/conf.h:2:10: fatal error: \
           'zmissing.h' file not found\n  Nothing was written to `made`.\n",
        ],
    );
    refused(
        &["--header", "bad.h"],
        &[
            "stilt: `bad.h` isn't C that clang accepts:\n  bad.h:2:7: error: unknown type name 'unknown'\n",
        ],
    );
    refused(
        &["--header", "png.h", "--link", "z z"],
        &["stilt: `z z` isn't a C library's name"],
    );
}
