//! Which files' declarations the module of a header holds (c.header-files).

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use super::clang::Clang;
use super::source::Source;

/// The headers of the C standard, which a header may need before it.
const STANDARD: [&str; 29] = [
    "assert.h",
    "complex.h",
    "ctype.h",
    "errno.h",
    "fenv.h",
    "float.h",
    "inttypes.h",
    "iso646.h",
    "limits.h",
    "locale.h",
    "math.h",
    "setjmp.h",
    "signal.h",
    "stdalign.h",
    "stdarg.h",
    "stdatomic.h",
    "stdbool.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "stdnoreturn.h",
    "string.h",
    "tgmath.h",
    "threads.h",
    "time.h",
    "uchar.h",
    "wchar.h",
    "wctype.h",
];

/// Where a file is, with the symbolic links on its path followed.
#[derive(Clone, Debug)]
pub(super) struct Place {
    path: PathBuf,
    /// Whether its directory is one that `#include <…>` searches, which many libraries share.
    is_shared: bool,
    /// Whether it is a header that `stilt` holds.
    is_carried: bool,
}

impl Place {
    /// The place of `file`, where `#include <…>` searches `directories`.
    pub(super) fn of(file: &str, directories: &[PathBuf], clang: &Clang) -> Self {
        let real = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_owned());
        let path = real(Path::new(file));
        let shares = |d: &PathBuf| Some(real(d).as_path()) == path.parent();
        Self {
            is_shared: directories.iter().any(shares),
            is_carried: clang.carries(&path),
            path,
        }
    }

    /// Whether it is a header of the C standard.
    fn is_standard(&self) -> bool {
        let is = |name: &str| self.path.file_name().is_some_and(|n| n == name);
        self.is_carried || self.is_shared && STANDARD.into_iter().any(is)
    }
}

/// The files that count for the header that the file `main` includes, where `declaring` holds the
/// files that declare a function, a variable or a type, and `place` finds a file.
pub(super) fn counted(
    source: &Source,
    main: &str,
    declaring: &HashSet<Rc<str>>,
    place: &dyn Fn(&str) -> Place,
) -> HashSet<Rc<str>> {
    let mut counted = HashSet::new();
    let every: Vec<(&Rc<str>, Place)> = (source.includes.values().flatten())
        .collect::<HashSet<_>>()
        .into_iter()
        .map(|file| (file, place(file)))
        .collect();
    let mut waiting: Vec<&Rc<str>> = source.includes.get(main).into_iter().flatten().collect();
    while let Some(file) = waiting.pop() {
        let at = place(file);
        if at.is_carried || !counted.insert(Rc::clone(file)) {
            continue;
        }
        if !declaring.contains(file) {
            let included = || source.includes.get(file).into_iter().flatten();
            // What it includes before the library's header isn't what it stands for.
            let others: Vec<&Rc<str>> = included().filter(|f| !place(f).is_standard()).collect();
            if others.is_empty() {
                waiting.extend(included());
            } else {
                waiting.extend(others);
            }
        } else if let (false, Some(directory)) = (at.is_shared, at.path.parent()) {
            let near = every.iter().filter(|(_, p)| p.path.starts_with(directory));
            counted.extend(near.map(|(file, _)| Rc::clone(file)));
        }
    }
    counted
}
