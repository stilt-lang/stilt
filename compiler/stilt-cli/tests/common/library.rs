//! Building libraries and the C programs that link them (c.static-library), which the tests
//! of libraries share.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

/// Builds the library `dir/out/NAME` of the program at `path`, with `release` or not.
pub(crate) fn library(path: &Path, dir: &Path, name: &str, release: bool) -> Output {
    built(
        path,
        dir,
        name,
        &[if release { "--release" } else { "--lib" }],
    )
}

/// Builds the shared library `dir/out/NAME` of the program at `path`, with `release` or not
/// (c.shared-library).
pub(crate) fn shared(path: &Path, dir: &Path, name: &str, release: bool) -> Output {
    let flags: &[&str] = if release {
        &["--shared", "--release"]
    } else {
        &["--shared"]
    };
    built(path, dir, name, flags)
}

/// Builds the library `dir/out/NAME` of the program at `path` with `--lib` and `flags`.
fn built(path: &Path, dir: &Path, name: &str, flags: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stilt"));
    command.arg("build").arg("--lib");
    command.args(flags.iter().filter(|f| **f != "--lib"));
    let built = command
        .arg("-o")
        .arg(dir.join("out").join(name))
        .arg(path)
        .env("STILT_HOME", dir.join("home"))
        .env_remove("STILT_CC")
        .output()
        .expect("stilt runs");
    super::stop_engine(path, path);
    built
}

/// Compiles and links the C program `source` with the libraries of `dir/out` that `names`
/// name, into `dir/NAME`.
pub(crate) fn link(dir: &Path, program: &str, source: &str, names: &[&str]) -> Output {
    let c = dir.join(format!("{program}.c"));
    fs::write(&c, source).expect("the C program can be written");
    let mut command = Command::new("cc");
    command
        .arg("-o")
        .arg(dir.join(program))
        .arg(&c)
        .arg("-I")
        .arg(dir.join("out"));
    for name in names {
        command.arg(dir.join("out").join(format!("lib{name}.a")));
    }
    // c.static-library: glibc keeps the math library apart from the C library.
    if cfg!(target_os = "linux") {
        command.arg("-lm");
    }
    command.output().expect("cc runs")
}

pub(crate) fn run(exe: &Path) -> Output {
    Command::new(exe).output().expect("the C program runs")
}
