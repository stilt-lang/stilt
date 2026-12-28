//! `stilt new --header` (c.package-from-header): what a C header declares, as a module of foreign
//! functions, C records and constants. Clang reads the header three times: its text after the
//! preprocessor, which holds the macros ([`source`]); its declarations ([`decls`]); and these with
//! questions about them after it ([`probes`]).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use clang::{Clang, Rejected};
use decls::{Declarations, Doc};
use module::Prelude;
use probes::Answers;
use records::Form;
use source::Source;
use types::Types;

mod clang;
mod decls;
mod docs;
mod files;
mod items;
mod module;
mod names;
mod probes;
mod records;
mod source;
#[cfg(test)]
mod tests;
mod tree;
mod types;

/// A header, as the command names it.
#[derive(Debug)]
pub(crate) enum Header {
    /// A file, by its absolute path.
    File(PathBuf),
    /// A name for `#include <…>`.
    Name(String),
}

/// The module of a header.
#[derive(Debug)]
pub(crate) struct Module {
    pub(crate) text: String,
    /// How the module's first line names the header.
    pub(crate) header: String,
    /// How many functions, types and constants it declares.
    pub(crate) counts: [usize; 3],
    pub(crate) left_out: usize,
}

/// Everything that is read of a header.
struct Read<'a> {
    source: &'a Source,
    declarations: &'a Declarations,
    types: &'a Types<'a>,
    answers: &'a Answers,
    forms: &'a [Form],
    /// The macros whose values were asked for, in the order of their names.
    macros: &'a [&'a str],
    /// The files whose declarations the module holds.
    counted: &'a HashSet<Rc<str>>,
    texts: RefCell<HashMap<Rc<str>, Rc<[u8]>>>,
}

impl Module {
    /// What the module holds, as the command's report says it.
    pub(crate) fn summary(&self) -> String {
        let count = |n: usize, one: &str| match n {
            1 => format!("1 {one}"),
            _ => format!("{n} {one}s"),
        };
        let [functions, types, constants] = self.counts;
        let mut summary = format!(
            "It declares {}, {} and {} of {}.",
            count(functions, "function"),
            count(types, "type"),
            count(constants, "constant"),
            self.header
        );
        if self.left_out > 0 {
            let _ = write!(
                summary,
                " The end of src/main.lt lists the {} left out.",
                count(self.left_out, "declaration")
            );
        }
        summary + "\n"
    }

    /// The README of the package `name` that holds the module.
    pub(crate) fn readme(&self, name: &str) -> String {
        format!(
            "# {name}\n\nThe declarations of `{}`, written by `stilt new`. A program calls a C \
             function in an `unsafe` block, so this package is the place for functions that wrap \
             the calls.\n\n```sh\nstilt check    # report errors and warnings\nstilt show     # \
             print the declarations\n```\n",
            self.header
        )
    }
}

impl Header {
    /// The header that `named` names: a file, or else a name that clang looks up.
    pub(crate) fn new(named: &Path) -> Self {
        let is_name = named.is_relative() && !named.starts_with(".") && !named.starts_with("..");
        if named.is_file() || !is_name {
            Self::File(std::path::absolute(named).unwrap_or_else(|_| named.to_owned()))
        } else {
            Self::Name(named.display().to_string())
        }
    }

    /// How a message and the module's first line name it: no path of the machine is in either.
    fn shown(&self) -> String {
        match self {
            Self::File(path) => path
                .file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().into_owned()),
            Self::Name(name) => format!("<{name}>"),
        }
    }

    /// The C that includes it.
    fn include(&self) -> String {
        match self {
            Self::File(path) => format!("#include \"{}\"\n", path.display()),
            Self::Name(name) => format!("#include <{name}>\n"),
        }
    }

    /// The error of a header that clang rejects, for the package in the directory `package`.
    fn rejected(&self, clang: &Clang, found: &Rejected, package: &str) -> String {
        let near = match self {
            Self::File(path) => path.parent(),
            Self::Name(_) => None,
        };
        let said = clang.relative(&found.message, near);
        // The main file holds the `#include` of the header, and an error there is of its name.
        let is_missing = said.starts_with("header.c:");
        let mut message = match self {
            Self::File(path) if is_missing => return format!("no header at {}", path.display()),
            Self::Name(name) if is_missing => {
                format!("no header `{name}` in the C include directories of this machine\n")
            }
            _ => {
                let name = self.shown();
                let name = name.trim_matches(['<', '>']);
                return format!(
                    "`{name}` isn't C that clang accepts:\n  {said}\n  Nothing was written to \
                     `{package}`."
                );
            }
        };
        for directory in &found.directories {
            let _ = writeln!(message, "  looked in {}", directory.display());
        }
        if clang.lacks_sdk() {
            message += "  The developer tools hold macOS's: `xcode-select --install`\n";
        }
        let name = self.shown();
        let name = name.trim_matches(['<', '>']);
        let _ = write!(
            message,
            "  Give its path: `stilt new {package} --header path/to/{name}`"
        );
        message
    }
}

/// The module of `header` for the host named `host`, whose C the clang at `path` reads for the
/// target `target`. `package` is the directory of the package, which messages name.
pub(crate) fn module(
    path: &Path,
    (target, host): (&'static str, &str),
    header: &Header,
    package: &str,
) -> Result<Module, String> {
    let clang = Clang::new(path, target)?;
    let include = header.include();
    let refused = |found: Rejected| header.rejected(&clang, &found, package);
    let (text, directories) = clang.preprocessed(&include).map_err(refused)?;
    let source = source::parse(&text);
    let (first, error) = clang.tree(&include)?;
    if let Some(message) = error {
        return Err(refused(Rejected {
            message,
            directories,
        }));
    }
    let main = clang.main().display().to_string();
    let counted = files::counted(&source, &main, &decls::declaring(&first), &|f| {
        files::Place::of(f, &directories, &clang)
    });
    let counts = |file: &str| counted.contains(file);
    let macros = source.expressions(&counts);
    let asked = probes::questions(&source, &macros, &Declarations::read(&first, &counts));
    drop(first);
    let (mut tree, _) = clang.tree(&(include + &asked))?;
    let is_answer = |n: &tree::Node| n.spot.as_ref().is_some_and(|s| *s.file == *main);
    let (answers, declared) = std::mem::take(&mut tree.inner)
        .into_iter()
        .partition(is_answer);
    tree.inner = declared;
    let answers = Answers::read(answers);
    let mut declarations = Declarations::read(&tree, &counts);
    answers.add_undeclared(&mut declarations);
    let types = answers.types(&declarations);
    let forms = records::forms(&types, &answers);
    let read = Read {
        source: &source,
        declarations: &declarations,
        types: &types,
        answers: &answers,
        forms: &forms,
        macros: &macros,
        counted: &counted,
        texts: RefCell::default(),
    };
    written(&read, header, host)
}

/// The module of what was read.
fn written(read: &Read<'_>, header: &Header, host: &str) -> Result<Module, String> {
    let (items, left_out) = items::items(read);
    let header = header.shown();
    let first = format!("The declarations of {header} for {host}, written by `stilt new`.");
    let text = module::text(&first, read, (&items, &left_out), prelude())?;
    let count = |is: fn(&items::What) -> bool| items.iter().filter(|i| is(&i.what)).count();
    Ok(Module {
        text,
        header,
        counts: [
            count(|w| matches!(w, items::What::Function { .. })),
            count(|w| matches!(w, items::What::Record(_))),
            count(|w| matches!(w, items::What::Constant { .. })),
        ],
        left_out: left_out.len(),
    })
}

/// The names of the prelude.
fn prelude() -> Prelude {
    use stilt_hir::scope::{Namespace, prelude_names};
    let db = stilt_db::Database::default();
    let names = prelude_names(&db, stilt_db::program(&db, Vec::new()));
    let of = |namespace| names::Taken::new(names.of(namespace).iter().map(ToString::to_string));
    Prelude {
        types: of(Namespace::Types),
        values: of(Namespace::Values),
    }
}

impl Read<'_> {
    fn counts(&self, file: &str) -> bool {
        self.counted.contains(file)
    }

    /// The bytes of a file of the header, or none when it can't be read again.
    fn text(&self, file: &Rc<str>) -> Rc<[u8]> {
        let mut texts = self.texts.borrow_mut();
        let read = || std::fs::read(&**file).unwrap_or_default().into();
        Rc::clone(texts.entry(Rc::clone(file)).or_insert_with(read))
    }

    /// The lines of a doc comment.
    fn doc(&self, doc: Option<&Doc>) -> Vec<String> {
        doc.map_or_else(Vec::new, |d| docs::text(&self.text(&d.file), d.bytes))
    }

    /// The doc of the type of the struct or union `at`: its name in C, why it is a handle type,
    /// and the header's own comment.
    fn record_doc(&self, at: usize) -> Vec<String> {
        let record = &self.declarations.records[at];
        let name = self.declarations.c_name(&record.tag);
        let mut lines = vec![match &self.forms[at] {
            Form::Record(_) => format!("{name}."),
            Form::Handle(None) => format!("{name}, whose members the header doesn't show."),
            Form::Handle(Some(why)) => format!("{name}, which isn't a C record: {why}."),
        }];
        let own = self.doc(record.doc.as_ref());
        if !own.is_empty() {
            lines.push(String::new());
            lines.extend(own);
        }
        lines
    }
}
