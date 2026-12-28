//! Two versions of a package, with a program that depends on it, as the tests of what a version
//! needs compare and run them.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A type with a field that a call can call, and one that none can.
pub(crate) const JOB: &str = "pub type Job = { size: i64, name: str, run: fn(i64) -> i64 }\n\n\
                   pub fn job() -> Job { Job { size: 1, name: \"j\", run: |n| n + 1 } }\n";
/// A program that calls the field `run` of a `Job`.
pub(crate) const MAIN_RUN: &str = "use geo\n\nfn main() / io {\n  let j = geo.job()\n  \
                        print(\"{j.run(3)} {j.name}\")\n}\n";

/// Two versions of a package `geo`, a program that depends on it, and in some cases a package `pool`
/// that both depend on.
pub(crate) struct Case {
    dir: PathBuf,
}

impl Case {
    /// The versions whose module `main` is `old` and `new`, and the program `main`.
    pub(crate) fn new(name: &str, old: &str, new: &str, main: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("stilt-names-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (side, geo) in [("old", old), ("new", new)] {
            write(
                &dir.join(side).join("geo/stilt.toml"),
                "[package]\nname = \"geo\"\n",
            );
            write(&dir.join(side).join("geo/src/main.lt"), geo);
            let entry = "[dependencies]\ngeo = { path = \"geo\" }\n";
            write(&dir.join(side).join("stilt.toml"), entry);
            write(&dir.join(side).join("src/main.lt"), main);
        }
        Self { dir }
    }

    /// The versions `old` and `new`, each the module `main` of `pool` and that of `geo`, which
    /// depends on it as the program does.
    pub(crate) fn over(
        name: &str,
        old: &(String, String),
        new: &(String, String),
        main: &str,
    ) -> Self {
        let case = Self::new(name, &old.1, &new.1, main);
        for (side, pool) in [("old", &old.0), ("new", &new.0)] {
            let dir = case.dir.join(side);
            write(&dir.join("pool/stilt.toml"), "[package]\nname = \"pool\"\n");
            write(&dir.join("pool/src/main.lt"), pool);
            let entry =
                "[package]\nname = \"geo\"\n\n[dependencies]\npool = { path = \"../pool\" }\n";
            write(&dir.join("geo/stilt.toml"), entry);
            let entries = "[dependencies]\ngeo = { path = \"geo\" }\npool = { path = \"pool\" }\n";
            write(&dir.join("stilt.toml"), entries);
        }
        case
    }

    /// What `stilt diff` prints of the two versions.
    pub(crate) fn diff(&self) -> String {
        let geo = |side: &str| self.dir.join(side).join("geo");
        text(&stilt(&["diff".as_ref(), &geo("old"), &geo("new")]).stdout)
    }

    /// What the program prints with a version, or its first error.
    pub(crate) fn run(&self, side: &str) -> String {
        let out = stilt(&["run".as_ref(), &self.dir.join(side)]);
        let err = text(&out.stderr);
        match err.find("[E") {
            Some(at) => err[at + 1..at + 6].to_owned(),
            None => text(&out.stdout),
        }
    }
}

fn write(path: &Path, content: &str) {
    std::fs::create_dir_all(path.parent().expect("a folder")).expect("the folder");
    std::fs::write(path, content).expect("a file");
}

fn stilt(args: &[&Path]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stilt"));
    command.args(args).output().expect("stilt runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}
