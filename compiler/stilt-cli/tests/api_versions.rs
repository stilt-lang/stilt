//! What of an effect, of a procedural macro and of a function's stored calls is part of a
//! package's API (versions.api): a `pub` effect's operations, each of which a handler implements,
//! a `pub` procedural macro's signature, while what the macro expands to is its body, and the
//! limits for which a function has a stored call open and those written on a function type
//! (versions.limitable-facts).

mod repos;

use repos::{Place, codes, message};

/// Checks a program that asks for the newest of versions 1.0.0 and 1.0.1 of `name`, which hold
/// `first` and `second`, and gives the check and the manifest it leaves.
fn newest(place: &Place, name: &str, first: &str, second: &str) -> (serde_json::Value, String) {
    let repo = place.repo(name);
    let toml = format!("[package]\nname = \"{name}\"\n");
    for (version, main) in [("1.0.0", first), ("1.0.1", second)] {
        repo.tag(version, &[("stilt.toml", &toml), ("src/main.lt", main)]);
    }
    let entry = format!("{name} = {{ from = \"{}\" }}", repo.url());
    let app_toml = format!("[package]\nname = \"app\"\n\n[dependencies]\n{entry}\n");
    let app = place.program(&[("stilt.toml", &app_toml), ("src/main.lt", "fn main() {}\n")]);
    let checked = place.check("home", &app);
    let written = std::fs::read_to_string(app.join("stilt.toml")).expect("the manifest");
    (checked, written)
}

/// Asserts that 1.0.1 needs a new major version, and isn't written.
fn needs_major(checked: &serde_json::Value, written: &str) {
    assert_eq!(codes(checked), ["E0604"], "{checked}");
    let needs = message(checked, "E0604");
    assert!(needs.contains("new major version, 2.0.0"), "{needs}");
    assert!(!written.contains("version = \"1.0.1\""), "{written}");
}

const LOG: &str = "pub effect Log {\n  fn log(line: str)\n}\n";
const LOG_FLUSHED: &str = "pub effect Log {\n  fn log(line: str)\n  fn flush()\n}\n";
const LOG_COUNTED: &str = "pub effect Log {\n  fn log(line: str) -> i64\n}\n";

/// An operation added to a `pub` effect breaks the handlers that other packages write, which
/// implement every operation, and one changed breaks their performances: each needs a new
/// major version (handlers.declaring-effect and handlers.handler-types).
#[test]
fn an_operation_added_to_an_effect_or_changed_needs_a_new_major_version() {
    let place = Place::new("effects");
    let (checked, written) = newest(&place, "flushed", LOG, LOG_FLUSHED);
    needs_major(&checked, &written);
    let (checked, written) = newest(&place, "counted", LOG, LOG_COUNTED);
    needs_major(&checked, &written);
}

const TWICE: &str = "use std.meta\n\npub macro twice(e: meta.Expr) -> meta.Expr {\n  \
                     quote { $e + $e }\n}\n";
const TWICE_TIMES: &str = "use std.meta\n\npub macro twice(e: meta.Expr) -> meta.Expr {\n  \
                           quote { $e * 2 }\n}\n";
const TWICE_TWO: &str = "use std.meta\n\npub macro twice(e: meta.Expr, f: meta.Expr) -> \
                         meta.Expr {\n  quote { $e + $f }\n}\n";

/// What a `pub` procedural macro expands to is its body, which a version may change freely,
/// while its signature decides which uses check, and a change to it needs a new major version
/// (macros.procedural-declarations).
#[test]
fn a_procedural_macro_s_signature_is_api_and_its_expansion_isnt() {
    let place = Place::new("macros");
    let (checked, written) = newest(&place, "expands", TWICE, TWICE_TIMES);
    assert_eq!(codes(&checked), Vec::<String>::new(), "{checked}");
    assert!(written.contains("version = \"1.0.1\""), "{written}");
    let (checked, written) = newest(&place, "signed", TWICE, TWICE_TWO);
    needs_major(&checked, &written);
}

const PLAIN: &str = "pub type Hooks = { f: fn(i64) -> i64, g: fn(i64) -> i64 without {alloc} }\n\n\
                     pub fn run(h: Hooks, x: i64) -> i64 { h.g(x) }\n";
const OPEN: &str = "pub type Hooks = { f: fn(i64) -> i64, g: fn(i64) -> i64 without {alloc} }\n\n\
                    pub fn run(h: Hooks, x: i64) -> i64 { h.f(x) }\n";
const RUN: &str = "pub fn run(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n";
const RUN_LIMITED: &str = "pub fn run(f: fn(i64) -> i64 without {alloc}, x: i64) -> i64 { f(x) }\n";

/// A function that opens a stored call for a limit can no longer be named as a value of a type
/// that names it (facts.limited-function-values), and a limit written on a function type in a
/// signature changes the signature: each needs a new major version, while closing a stored call
/// needs a new minor one (versions.limitable-facts).
#[test]
fn an_open_stored_call_or_a_function_type_s_limits_need_a_new_major_version() {
    let place = Place::new("stored");
    let (checked, written) = newest(&place, "opened", PLAIN, OPEN);
    needs_major(&checked, &written);
    // Closing one breaks no caller, so it needs a new minor version, not a major one.
    let (checked, _) = newest(&place, "closed", OPEN, PLAIN);
    let needs = message(&checked, "E0604");
    assert!(needs.contains("new minor version, 1.1.0"), "{needs}");
    let (checked, written) = newest(&place, "limited", RUN, RUN_LIMITED);
    needs_major(&checked, &written);
}
