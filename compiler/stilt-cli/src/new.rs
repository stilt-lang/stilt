//! `stilt new`: a package in a directory of its own, with its manifest, a module, a test and a
//! README, which checks, runs and tests as it is. With `--header` its module declares what a C
//! header declares ([`header`]).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use stilt_codegen_clif::Target;

use crate::report::Report;

mod header;

/// What a new package holds.
enum Kind {
    Program,
    Library,
    /// The declarations of a C header.
    Header(header::Module),
}

/// What `stilt new PATH [--lib | --header FILE [--link NAME]...]` writes, as a report: the files
/// of a package named for the directory's last component, which must not exist or be empty.
pub(crate) fn command(path: &Path, lib: bool, header: Option<(PathBuf, Vec<String>)>) -> Report {
    let Some(name) = path.file_name().map(|n| n.to_string_lossy().into_owned()) else {
        return Report::refuse(&format!("{} names no directory", path.display()));
    };
    if !stilt_pkg::manifest::is_package_name(&name) {
        return Report::refuse(&format!(
            "`{name}` can't name a package: a package's name is a lowercase identifier, such \
             as `report` or `csv_tools`, and not `main`, `std` or a reserved word"
        ));
    }
    if std::fs::read_dir(path).is_ok_and(|mut d| d.next().is_some()) {
        return Report::refuse(&format!(
            "{} already exists and isn't empty",
            path.display()
        ));
    }
    let (kind, links, fetched) = match header {
        None if lib => (Kind::Library, Vec::new(), String::new()),
        None => (Kind::Program, Vec::new(), String::new()),
        Some((file, links)) => match declarations(path, &file, &links) {
            Ok((module, fetched)) => (Kind::Header(module), links, fetched),
            Err(message) => return Report::refuse(&message),
        },
    };
    if let Err(message) = write(path, &name, &kind, &links) {
        return Report::refuse(&message);
    }
    let next = match kind {
        Kind::Program => "run",
        Kind::Library => "test",
        Kind::Header(_) => "check",
    };
    Report {
        stdout: format!(
            "Created the {} `{name}` in {}.\n{}\nNext:\n  cd {}\n  stilt {next}\n",
            match kind {
                Kind::Program => "program",
                Kind::Library | Kind::Header(_) => "library",
            },
            path.display(),
            match &kind {
                Kind::Header(module) => module.summary(),
                Kind::Program | Kind::Library => String::new(),
            },
            path.display(),
        ),
        stderr: fetched,
        ..Report::default()
    }
}

/// The module of the header that `file` names, for the package in the directory `path`, which
/// links the libraries `links`, and the line that reports the fetch of clang, when it was fetched.
fn declarations(
    path: &Path,
    file: &Path,
    links: &[String],
) -> Result<(header::Module, String), String> {
    let is_wrong = |name: &&String| !stilt_pkg::manifest::is_library_name(name);
    if let Some(name) = links.iter().find(is_wrong) {
        return Err(format!(
            "`{name}` isn't a C library's name, of letters, digits, `_`, `-` and `.`: \
             `--link z` links the library that the linker finds as `-lz`"
        ));
    }
    let named = std::env::var_os("STILT_TOOLCHAIN").map(PathBuf::from);
    let toolchain = crate::link::toolchain(named.as_deref())?;
    let host = Target::host().ok_or("this machine has no clang that reads headers")?;
    let environment = crate::release::Environment::here();
    let (clang, fetched) = crate::release::compiler::find(&environment, &toolchain, host)?;
    let target = match host {
        Target::Aarch64Macos => "arm64-apple-macos11",
        Target::X86_64Linux => "x86_64-unknown-linux-gnu",
        Target::Aarch64Linux => "aarch64-unknown-linux-gnu",
        Target::Wasm32Wasip1 => "wasm32-wasip1",
    };
    let module = header::module(
        &clang.path,
        (target, host.name()),
        &header::Header::new(file),
        &path.display().to_string(),
    )?;
    Ok((module, fetched.unwrap_or_default()))
}

/// Writes the files of a package.
fn write(path: &Path, name: &str, kind: &Kind, links: &[String]) -> Result<(), String> {
    let edition = stilt_pkg::edition::newest().name;
    let mut manifest = format!("[package]\nname = \"{name}\"\nedition = \"{edition}\"\n");
    if !links.is_empty() {
        let links: Vec<String> = links.iter().map(|l| format!("\"{l}\"")).collect();
        let _ = writeln!(manifest, "link = [{}]", links.join(", "));
    }
    let module = match kind {
        Kind::Program => program(name),
        Kind::Library => library(),
        Kind::Header(module) => module.text.clone(),
    };
    let files = [
        ("stilt.toml", manifest),
        ("src/main.lt", module),
        ("README.md", readme(name, kind)),
    ];
    for (file, text) in &files {
        let at = path.join(file);
        at.parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::write(&at, text))
            .map_err(|e| format!("cannot write {}: {e}", at.display()))?;
    }
    Ok(())
}

fn program(name: &str) -> String {
    format!(
        "/// The greeting this program prints.\n\
         fn greeting(who: str) -> str {{ \"Hello, {{who}}!\" }}\n\n\
         fn main() / io {{\n  print(greeting(\"{name}\"))\n}}\n\n\
         test \"greets by name\" {{\n  assert greeting(\"you\") == \"Hello, you!\"\n}}\n"
    )
}

fn library() -> String {
    "/// The sum of `xs`.\n\
     /// ex: total([1, 2, 3]) == 6\n\
     pub fn total(xs: List<i64>) -> i64 {\n  var sum = 0\n  for x in xs { sum += x }\n  sum\n}\n\n\
     test \"an empty list sums to zero\" {\n  assert total([]) == 0\n}\n"
        .to_owned()
}

/// The README, whose `show` names a function, since a module's skeleton shows no facts
/// (facts.visibility).
fn readme(name: &str, kind: &Kind) -> String {
    let (run, function) = match kind {
        Kind::Library => (
            "stilt test     # run the tests and the doc examples",
            "total",
        ),
        Kind::Program => (
            "stilt run      # run the program\nstilt test     # run its tests",
            "greeting",
        ),
        Kind::Header(module) => return module.readme(name),
    };
    format!(
        "# {name}\n\n```sh\nstilt check    # report errors and warnings\n{run}\n\
         stilt show main.{function}  # what the compiler infers about `{function}`\n```\n"
    )
}
