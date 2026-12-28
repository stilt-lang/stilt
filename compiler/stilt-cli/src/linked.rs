//! What a target whose executables load no library gives of the foreign functions that a program
//! calls (c.linked-functions): those that its C library lacks, and for WebAssembly, the types of
//! those that it defines. The back ends make each call from it, and the build names on stderr those
//! that end the program.

mod library;
mod wasm;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;

use stilt_codegen_c::{CFunctions, Signature};
use stilt_codegen_clif::Target;
use stilt_db::{Database, Program};
use stilt_mir::Foreign;
use stilt_mir::mir::Function;
use stilt_syntax::ast;

use self::library::{Defined, Libraries};
use crate::link::Linking;

/// The files that a Linux executable links, in the linker's order ([`crate::link`]).
const LINUX: &[&str] = &[
    "crt1.o",
    "crti.o",
    "crtbegin.o",
    "libstilt_runtime.a",
    "libunwind.a",
    "libc.a",
    "crtend.o",
    "crtn.o",
];

/// The files that a WebAssembly module links, in the linker's order ([`crate::wasm`]).
const WASM: &[&str] = &[
    "crt1-command.o",
    "libstilt_runtime.a",
    "libc.a",
    "libclang_rt.builtins.a",
];

/// What the target's C library gives of the foreign functions that a program calls.
#[derive(Debug, Default)]
pub(crate) struct Linked<'a> {
    /// The functions called, by their declarations.
    called: BTreeSet<&'a Foreign>,
    /// The symbols that the library lacks.
    missing: BTreeSet<String>,
    /// The types of the functions that WebAssembly's library defines.
    types: BTreeMap<String, Signature>,
}

/// What the target of `linking` gives of the foreign functions that `functions` call: nothing to
/// say when they call none, or when its executables load libraries.
pub(crate) fn linked<'a>(
    functions: &'a [Arc<Function>],
    linking: &Linking<'_>,
) -> Result<Linked<'a>, String> {
    let mut linked = Linked::default();
    if linking.target.loads_libraries() {
        return Ok(linked);
    }
    linked.called = stilt_codegen_c::called(functions);
    if linked.called.is_empty() {
        return Ok(linked);
    }
    let dir = crate::link::toolchain(linking.toolchain)?.join(linking.target.name());
    let names = if linking.target.cranelift() {
        LINUX
    } else {
        WASM
    };
    let files = names
        .iter()
        .map(|name| read(&dir, name))
        .collect::<Result<Vec<_>, String>>()?;
    let mut libraries = Libraries::default();
    for (name, bytes) in names.iter().zip(&files) {
        libraries.add(bytes).map_err(|e| unreadable(name, e))?;
    }
    for c in &linked.called {
        match libraries
            .function(&c.name)
            .map_err(|e| unreadable(&c.name, e))?
        {
            None => {
                linked.missing.insert(c.name.clone());
            }
            Some(Defined::WebAssembly(types)) => {
                linked.types.insert(c.name.clone(), types);
            }
            Some(Defined::Native) => {}
        }
    }
    Ok(linked)
}

/// The bytes of a file of the target's part of the toolchain.
fn read(dir: &Path, name: &str) -> Result<Vec<u8>, String> {
    let path = crate::link::part(dir, name)?;
    std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))
}

/// A library of the toolchain that doesn't read as one.
fn unreadable(what: &str, e: object::Error) -> String {
    format!("cannot read the toolchain's C library, at {what}: {e}")
}

impl Linked<'_> {
    /// How C reaches the foreign functions of an executable for `target`.
    pub(crate) fn c_functions(&self, target: Target) -> CFunctions {
        if target.loads_libraries() {
            CFunctions::Found
        } else if target.cranelift() {
            CFunctions::Linked(self.missing.clone())
        } else {
            CFunctions::WebAssembly(self.types.clone())
        }
    }

    /// The symbols that the target's C library lacks.
    pub(crate) fn missing(&self) -> BTreeSet<String> {
        self.missing.clone()
    }

    /// A line for each function whose calls end the program, by the place of its declaration.
    pub(crate) fn notes(&self, db: &Database, program: Program, target: Target) -> String {
        let mut notes = String::new();
        for c in &self.called {
            let why = if self.missing.contains(&c.name) {
                format!("{target} has no C function `{}`", c.name)
            } else {
                let declared = Signature::of(c);
                match self.types.get(&c.name) {
                    Some(types) if !types.takes(&declared) => format!(
                        "the C function `{}` is {types} on {target}, and is declared {declared}",
                        c.name
                    ),
                    _ => continue,
                }
            };
            let at = place(db, program, c).map_or_else(String::new, |at| format!("{at}: "));
            let _ = writeln!(notes, "stilt: {at}{why}, so its call ends the program");
        }
        notes
    }
}

/// The place of a foreign function's declaration, as a diagnostic writes it.
fn place(db: &Database, program: Program, c: &Foreign) -> Option<String> {
    program.files(db).iter().find_map(|&file| {
        if stilt_hir::module_hir(db, program, file).name != c.item.home {
            return None;
        }
        let tree = stilt_db::parse(db, file).tree();
        let name = tree.items().find_map(|item| match item {
            ast::Item::Fn(f) if f.is_foreign() => {
                (f.name()?.ident()).filter(|name| name.text() == c.item.name.as_str())
            }
            _ => None,
        })?;
        let text = crate::report::text(db, file);
        let path = file.path(db);
        let at = stilt_diag::File::new(path, &text).position(name.text_range().start());
        Some(format!("{path}:{at}"))
    })
}
