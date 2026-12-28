//! The clang of release builds as the reader of a header (builds.finding-clang): its archive holds
//! no header, so it gets those of the C compiler from here and those of the C library from the
//! host.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::tree::{self, Node};

/// The headers that come with a C compiler and not with a C library, which `stilt` holds.
const CARRIED: [(&str, &str); 9] = [
    ("float.h", include_str!("include/float.h")),
    ("iso646.h", include_str!("include/iso646.h")),
    ("limits.h", include_str!("include/limits.h")),
    ("stdalign.h", include_str!("include/stdalign.h")),
    ("stdarg.h", include_str!("include/stdarg.h")),
    ("stdatomic.h", include_str!("include/stdatomic.h")),
    ("stdbool.h", include_str!("include/stdbool.h")),
    ("stddef.h", include_str!("include/stddef.h")),
    ("stdnoreturn.h", include_str!("include/stdnoreturn.h")),
];

/// The macros of the vector instructions that clang's targets have. Without them, a header names no
/// vector, which no declaration holds, and includes no header of clang's for them.
const VECTORS: [&str; 5] = [
    "-U__ARM_NEON",
    "-U__ARM_NEON__",
    "-U__MMX__",
    "-U__SSE__",
    "-U__SSE2__",
];

/// A clang that reads C for one target, with a directory of its own for what it reads, which goes
/// when it does.
#[derive(Debug)]
pub(super) struct Clang {
    path: PathBuf,
    target: &'static str,
    /// The macOS SDK, whose headers are the host's C library's.
    sdk: Option<PathBuf>,
    directory: PathBuf,
}

/// What clang says of C that it rejects.
#[derive(Debug)]
pub(super) struct Rejected {
    /// Its first message, with the file, the line and the column.
    pub(super) message: String,
    /// The directories that `#include <…>` searches.
    pub(super) directories: Vec<PathBuf>,
}

/// How many directories this process has made.
static DIRECTORIES: AtomicUsize = AtomicUsize::new(0);

impl Clang {
    /// The clang at `path`, reading C for the target that clang calls `target`.
    pub(super) fn new(path: &Path, target: &'static str) -> Result<Self, String> {
        let n = DIRECTORIES.fetch_add(1, Ordering::Relaxed);
        let name = format!("stilt-header-{}-{n}", std::process::id());
        let directory = std::env::temp_dir().join(name);
        let include = directory.join("include");
        let written = std::fs::create_dir_all(&include).and_then(|()| {
            (CARRIED.iter()).try_for_each(|(name, text)| std::fs::write(include.join(name), text))
        });
        written.map_err(|e| format!("cannot write {}: {e}", directory.display()))?;
        Ok(Self {
            path: path.to_owned(),
            target,
            sdk: sdk(),
            directory: directory.canonicalize().unwrap_or(directory),
        })
    }

    /// The file that holds the C that [`Self::preprocessed`] and [`Self::tree`] are given.
    pub(super) fn main(&self) -> PathBuf {
        self.directory.join("header.c")
    }

    /// Whether the developer tools that hold macOS's C headers aren't there.
    pub(super) fn lacks_sdk(&self) -> bool {
        cfg!(target_os = "macos") && self.sdk.is_none()
    }

    /// `message` with the files of the directory `near` named from there, and [`Self::main`] by
    /// its name alone.
    pub(super) fn relative(&self, message: &str, near: Option<&Path>) -> String {
        let from = |directory: &Path| message.strip_prefix(&format!("{}/", directory.display()));
        from(&self.directory)
            .or_else(|| near.and_then(from))
            .unwrap_or(message)
            .to_owned()
    }

    /// Whether `path` is one of the headers that `stilt` holds.
    pub(super) fn carries(&self, path: &Path) -> bool {
        path.starts_with(&self.directory)
    }

    /// `source` after the preprocessor, with its macros, and the directories that `#include <…>`
    /// searches.
    pub(super) fn preprocessed(&self, source: &str) -> Result<(String, Vec<PathBuf>), Rejected> {
        let (accepted, stdout, stderr) = self.run(source, &["-E", "-dD", "-v"]);
        let searched = stderr
            .split_once("#include <...> search starts here:\n")
            .and_then(|(_, rest)| rest.split_once("End of search list."))
            .map_or("", |(list, _)| list);
        let directories = (searched.lines().map(str::trim))
            .filter(|l| !l.ends_with(" (framework directory)"))
            .map(PathBuf::from)
            .filter(|d| !self.carries(d))
            .collect();
        if accepted {
            Ok((String::from_utf8_lossy(&stdout).into_owned(), directories))
        } else {
            Err(Rejected {
                message: first_error(&stderr),
                directories,
            })
        }
    }

    /// The syntax tree of `source`, which holds what clang could read of it, and clang's first
    /// error when it has one.
    pub(super) fn tree(&self, source: &str) -> Result<(Node, Option<String>), String> {
        let arguments = [
            "-fsyntax-only",
            "-ferror-limit=0",
            "-Xclang",
            "-skip-function-bodies",
            "-Xclang",
            "-ast-dump=json",
        ];
        let (accepted, stdout, stderr) = self.run(source, &arguments);
        let error = (!accepted).then(|| first_error(&stderr));
        let tree = tree::parse(&stdout).map_err(|e| {
            let error = error.clone().unwrap_or_default();
            format!("cannot read the syntax tree of clang: {e}\n  {error}")
        })?;
        Ok((tree, error))
    }

    /// Whether clang accepts `source` with `arguments`, and what it prints.
    fn run(&self, source: &str, arguments: &[&str]) -> (bool, Vec<u8>, String) {
        let main = self.main();
        let mut command = Command::new(&self.path);
        command
            .args(["-target", self.target, "-std=gnu17", "-x", "c", "-w"])
            .args(VECTORS)
            .args(["-fno-color-diagnostics", "-fno-caret-diagnostics"])
            .arg("-resource-dir")
            .arg(&self.directory);
        if let Some(sdk) = &self.sdk {
            command.args([OsString::from("-isysroot"), sdk.into()]);
        }
        command.args(arguments).arg(&main);
        let output = std::fs::write(&main, source).and_then(|()| command.output());
        match output {
            Ok(o) => {
                let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
                (o.status.success(), o.stdout, stderr)
            }
            Err(e) => (
                false,
                Vec::new(),
                format!("error: cannot run {}: {e}", self.path.display()),
            ),
        }
    }
}

impl Drop for Clang {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// The first error of what clang printed.
fn first_error(stderr: &str) -> String {
    let is_error = |l: &&str| l.contains("error: ");
    let first = stderr.lines().find(is_error);
    first.unwrap_or(stderr.trim()).to_owned()
}

/// The macOS SDK of this machine: the one that `SDKROOT` names, or that of the developer tools
/// that `xcode-select` names.
fn sdk() -> Option<PathBuf> {
    if !cfg!(target_os = "macos") {
        return None;
    }
    if let Some(named) = std::env::var_os("SDKROOT") {
        return Some(named.into());
    }
    let selected = Command::new("xcode-select").arg("-p").output().ok()?;
    let tools = PathBuf::from(String::from_utf8(selected.stdout).ok()?.trim());
    ["", "Platforms/MacOSX.platform/Developer"]
        .iter()
        .map(|part| tools.join(part).join("SDKs/MacOSX.sdk"))
        .find(|sdk| sdk.exists())
}
