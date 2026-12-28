//! Headers read for targets that aren't the host: `long`, `char` and addresses have each target's
//! width and sign, whatever the machine the tests run on.

use std::path::{Path, PathBuf};

use super::{Header, Module};

/// The module of the header `text`, for the target that clang calls `target`.
fn module(name: &str, target: &'static str, text: &str) -> Module {
    let directory = format!("stilt-header-test-{name}-{target}-{}", std::process::id());
    let directory = std::env::temp_dir().join(directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    let file = directory.join("sizes.h");
    std::fs::write(&file, text).expect("a header");
    let found = super::module(&clang(), (target, "a-host"), &Header::File(file), "sizes");
    std::fs::remove_dir_all(&directory).expect("the directory goes");
    found.expect("a module")
}

/// The clang of the toolchain that the build assembles.
fn clang() -> PathBuf {
    let target = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target");
    target.join("stilt-toolchain/clang/bin/clang")
}

/// A header of the types whose width or sign C leaves to the target.
const SIZES: &str = "#include <stddef.h>\n\
    #define WORD_MAX (__LONG_MAX__ * 2UL + 1)\n\
    #define LONG_BYTES sizeof(long)\n\
    struct sizes { char letter; long word; void *at; char name[2]; };\n\
    unsigned long measure(struct sizes *sizes, size_t count, char *text);\n\
    long double precise(void);\n";

/// What the module of [`SIZES`] holds before its last comment.
fn sizes(char: &str, word: &str, max: &str, bytes: u32) -> String {
    format!(
        "// The declarations of sizes.h for a-host, written by `stilt new`.\n\n\
         use std.array\nuse std.c\n\n\
         pub const WORD_MAX: u{word} = {max}\npub const LONG_BYTES: u{word} = {bytes}\n\n\
         /// C's `struct sizes`.\n\
         pub type Sizes = {{ letter: {char}, word: i{word}, at: c.Ptr<()>, \
         name: array.Array<{char}, 2> }}\n\n\
         pub extern fn measure(sizes: c.Ptr<Sizes>, count: u{word}, text: c.Ptr<{char}>) -> u{word}\n"
    )
}

/// `long` and addresses are of 8 bytes on a target of 64 bits and of 4 on WebAssembly, `char` has
/// no sign on Linux for ARM, and `long double` is a `double` on macOS only.
#[test]
fn a_header_has_the_types_of_its_target() {
    let left_out =
        "\n// Left out:\n// - `precise` gives the type `long double`, which Stilt doesn't have.\n";
    let max = u64::MAX.to_string();
    let apple = module("types", "arm64-apple-macos11", SIZES).text;
    let precise = "pub extern fn precise() -> f64\n";
    assert_eq!(apple, sizes("i8", "64", &max, 8) + precise);
    let arm = module("types", "aarch64-unknown-linux-gnu", SIZES).text;
    assert_eq!(arm, sizes("u8", "64", &max, 8) + left_out);
    let intel = module("types", "x86_64-unknown-linux-gnu", SIZES).text;
    assert_eq!(intel, sizes("i8", "64", &max, 8) + left_out);
    let wasm = module("types", "wasm32-wasip1", SIZES).text;
    let max = u32::MAX.to_string();
    assert_eq!(wasm, sizes("i8", "32", &max, 4) + left_out);
}

/// A function that C gives another symbol has that one, and one whose symbol no declaration can
/// give is left out, as is the second of two functions with one symbol (c.foreign-symbols).
#[test]
fn a_function_has_its_symbol() {
    let header = "int first(void) __asm(\"_actual\");\n\
        int second(void) __asm(\"_actual\");\n\
        int third(void) __asm(\"_third$NEW\");\n\
        int fourth(void) __asm(\"_stilt_run\");\n\
        int fifth(void) __asm(\"_fifth\");\n";
    let found = module("symbols", "arm64-apple-macos11", header);
    assert_eq!(
        found.text,
        "// The declarations of sizes.h for a-host, written by `stilt new`.\n\n\
         pub extern fn first() -> i32 = \"actual\"\npub extern fn fifth() -> i32\n\n\
         // Left out:\n\
         // - `second` has the symbol of another function, `actual`.\n\
         // - `third` has the symbol `_third$NEW`, which no declaration can give.\n\
         // - `fourth` has the symbol `_stilt_run`, which no declaration can give.\n"
    );
    assert_eq!((found.counts, found.left_out), ([2, 0, 0], 3));
}

/// A header that only defines macros and includes others stands for these (c.header-files).
#[test]
fn a_header_without_declarations_stands_for_those_it_includes() {
    let directory = std::env::temp_dir().join(format!("stilt-header-own-{}", std::process::id()));
    std::fs::create_dir_all(directory.join("library/below")).expect("a directory");
    let write = |name: &str, text: &str| {
        std::fs::write(directory.join(name), text).expect("a header");
        Header::File(directory.join(name))
    };
    write(
        "library/api.h",
        "#ifdef WIDE\nlong wide(void);\n#endif\n#include \"below/part.h\"\n#include \"../other.h\"\n",
    );
    write("library/below/part.h", "int part(void);\n");
    write("other.h", "int other(void);\n");
    let own = "#define WIDE 1\n#include \"library/api.h\"\n";
    let own = write("own.h", own);
    let found = super::module(&clang(), ("arm64-apple-macos11", "a-host"), &own, "sizes");
    std::fs::remove_dir_all(&directory).expect("the directory goes");
    assert_eq!(
        found.expect("a module").text,
        "// The declarations of own.h for a-host, written by `stilt new`.\n\n\
         pub const WIDE: i32 = 1\n\n\
         pub extern fn wide() -> i64\npub extern fn part() -> i32\n"
    );
}
