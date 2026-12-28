//! Faults, which end a process by a signal unless something catches them: the overflow of the stack
//! of a handler's body, which ends the program as any stack overflow does (program.exit-statuses),
//! and a fault that only a bug or C code can cause, which is reported before the signal ends the
//! process, with the test that ran.

use std::os::unix::process::ExitStatusExt as _;
use std::path::Path;
use std::process::{Command, Output};

mod common;

/// A handler's body that resumes, so that it runs on a stack of its own, then calls itself
/// without end, once the program left a line open on standard error.
const DEEP: &str = "use std.io\n\neffect Ask {\n  fn ask() -> i64\n}\n\n\
                    fn deep(n: i64) -> i64 { if n == 0 { 0 } else { 1 + deep(n + 1) } }\n\n\
                    fn asked() -> i64 {\n  let h = handler Ask -> i64 {\n    \
                    fn ask() -> i64 {\n      let r = resume(1)\n      r + deep(1)\n    }\n  }\n  \
                    with h { Ask.ask() + 1 }\n}\n\n\
                    fn main() / io {\n  print(\"before\")\n  io.ewrite(\"half\")\n  \
                    print(\"{asked()}\")\n}\n\n\
                    test \"asks\" {\n  io.write(\"half\")\n  assert asked() == 2\n}\n";

/// Checks that a stack overflow ended `ran`, with its report on a line of its own.
fn overflowed(how: &str, ran: &Output) {
    assert_eq!(ran.status.code(), Some(134), "{how}: {ran:?}");
    let stderr = common::stderr(ran);
    assert!(
        stderr.ends_with("half\nfatal: stack overflow\n"),
        "{how}: {stderr}"
    );
}

#[test]
fn a_stack_overflow_in_a_handlers_body_is_reported_as_any_other() {
    let path = common::file("faults", "deep", DEEP);
    let file = path.to_str().expect("a path in UTF-8");
    let ran = common::stilt(&["run", file], None);
    overflowed("run", &ran);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "before\n");
    let tested = common::stilt(&["test", "--json", file], None);
    common::stop_engine(Path::new("."), &path);
    overflowed("test", &tested);
    for (name, args) in [("debug", &[][..]), ("release", &["--release"][..])] {
        let exe = path.with_file_name(name);
        let out = exe.to_str().expect("a path in UTF-8");
        let built = common::stilt(&[&["build"][..], args, &["-o", out, file]].concat(), None);
        assert!(built.status.success(), "{built:?}");
        let ran = Command::new(&exe).output().expect("the program runs");
        overflowed(name, &ran);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "before\n");
    }
}

/// A test that reads the null pointer, after one that passes.
const NULL: &str = "use std.c\n\ntest \"passes\" { assert true }\n\n\
                    test \"reads nothing\" {\n  let p: c.Ptr<i64> = c.null()\n  \
                    let n = unsafe because \"no address is null, so this faults\" { p.read() }\n  \
                    assert n == 0\n}\n";

#[test]
fn a_fault_says_which_test_ran_before_the_signal_ends_the_process() {
    let path = common::file("faults", "null", NULL);
    let file = path.to_str().expect("a path in UTF-8");
    let ran = common::stilt(&["test", "--json", file], None);
    common::stop_engine(Path::new("."), &path);
    let stderr = common::stderr(&ran);
    assert!(ran.status.signal().is_some(), "{ran:?}");
    assert!(ran.stdout.is_empty(), "{ran:?}");
    let report = stderr.lines().last().unwrap_or_default();
    assert!(report.starts_with("fatal: "), "{stderr}");
    assert!(report.contains(" at address 0x0 (code "), "{stderr}");
    assert!(
        report.ends_with(" while running main.lt:5: test \"reads nothing\""),
        "{stderr}"
    );
}
