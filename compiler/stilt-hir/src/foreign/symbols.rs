//! The C symbols of a program's foreign functions (c.foreign-symbols): E0354 at a string that no
//! function of C has as its name, and at a declaration whose types disagree with those of the first
//! of its package with the same symbol.

use std::collections::{HashMap, HashSet};

use stilt_db::{Db, Program, SourceFile};
use stilt_diag::{Diagnostic, codes};
use stilt_syntax::ast::{self, AstNode};
use stilt_syntax::text::string_value;
use stilt_syntax::{SyntaxToken, TextRange};

use super::file_foreign;
use crate::exports::CType;
use crate::hir::{FnDecl, Param};
use crate::scope::local_path;

/// What the names of the runtime's functions begin with.
const RUNTIME: &str = "stilt_";

/// A foreign function's symbol, with what the declarations of one symbol must agree on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    name: String,
    symbol: String,
    /// Whether a string gives it.
    written: bool,
    /// The string, or the function's name when it has none.
    at: TextRange,
    params: Vec<Option<CType>>,
    result: Option<CType>,
}

/// Whether `name` is an identifier of C, in ASCII.
fn is_identifier(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The error of the string that gives `f`'s symbol.
pub(super) fn refused(f: &ast::Fn) -> Option<Diagnostic> {
    let string = f.symbol()?;
    let symbol = string_value(&string);
    let (message, help) = if !is_identifier(&symbol) {
        (
            format!("`{symbol}` isn't a name that a C function can have"),
            "A C name holds letters, digits and `_`, and doesn't start with a digit. Copy it from \
             the header. The library that holds it goes in `link`, in `stilt.toml`.",
        )
    } else if symbol.starts_with(RUNTIME) {
        (
            format!("`{symbol}` is a name of Stilt's runtime, which no C function has"),
            "The names that begin with `stilt_` are the runtime's own. Give the name that the C \
             library's header declares.",
        )
    } else {
        return None;
    };
    Some(Diagnostic::new(codes::E0354, string.text_range(), message).with_help(help))
}

/// The symbol of `f`, whose declaration resolves to `decl`.
pub(super) fn declared(f: &ast::Fn, decl: Option<&FnDecl>) -> Option<Declared> {
    let (name, decl) = (f.name()?, decl?);
    let written = f.symbol();
    let at = (written.as_ref()).map_or_else(|| name.syntax().text_range(), SyntaxToken::text_range);
    let params = decl.params.iter().map(|p| match p {
        Param::Param(_, t, _) => CType::passed(t),
        Param::SelfParam(..) => None,
    });
    Some(Declared {
        name: name.text(),
        symbol: written.as_ref().map_or_else(|| name.text(), string_value),
        written: written.is_some(),
        at,
        params: params.collect(),
        result: decl.ret.as_ref().and_then(CType::passed),
    })
}

/// c.foreign-symbols: each foreign function that disagrees with the first of its package with its
/// symbol, in the order of c.library-header, when a string gives the symbol in any of them.
#[salsa::tracked(returns(ref))]
pub fn symbol_errors(db: &dyn Db, program: Program) -> Vec<(SourceFile, Diagnostic)> {
    let mut keyed = Vec::new();
    for &file in program.files(db) {
        let symbols = &file_foreign(db, program, file).symbols;
        if !symbols.is_empty() {
            let package = stilt_db::package_of(db, program, file);
            keyed.push((package, local_path(db, program, file), file, symbols));
        }
    }
    keyed.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.as_str().cmp(b.1.as_str())));
    let given: HashSet<(usize, &str)> = (keyed.iter())
        .flat_map(|(package, _, _, symbols)| symbols.iter().map(move |d| (*package, d)))
        .filter(|(_, d)| d.written)
        .map(|(package, d)| (package, d.symbol.as_str()))
        .collect();
    let mut firsts: HashMap<(usize, &str), (&Declared, &str)> = HashMap::new();
    let mut found = Vec::new();
    for (package, path, file, symbols) in &keyed {
        for d in *symbols {
            let key = (*package, d.symbol.as_str());
            let (first, module) = *firsts.entry(key).or_insert((d, path.as_str()));
            if given.contains(&key) && (&first.params, first.result) != (&d.params, d.result) {
                let other = if module == path.as_str() || module.is_empty() {
                    first.name.clone()
                } else {
                    format!("{module}.{}", first.name)
                };
                found.push((*file, disagrees(d, &other)));
            }
        }
    }
    found
}

/// The error of `d`, whose types aren't those of `other`, the first with its symbol.
fn disagrees(d: &Declared, other: &str) -> Diagnostic {
    let message = format!(
        "`{other}` declares the C function `{}` with other types",
        d.symbol
    );
    Diagnostic::new(codes::E0354, d.at, message).with_help(
        "One C function has one signature. Give both declarations the header's types: the same \
         numbers in the same places, though a `c.Ptr` may point at another type.",
    )
}
