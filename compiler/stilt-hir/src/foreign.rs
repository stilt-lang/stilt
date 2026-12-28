//! The foreign functions of a program, which C gives, written `extern fn` without a body
//! (c.foreign-functions): E0353 at each part of a signature that C can't take
//! (c.foreign-functions and c.types-c-takes). The parts that a foreign function has no place for
//! are read from the syntax, where they are written, and its types as they resolve, so that
//! `c.Ptr<u8>` is `std.c`'s however the module names it.

use stilt_db::{Db, Program, SourceFile};
use stilt_diag::{Diagnostic, Edit, Fix, codes};
use stilt_syntax::TextRange;
use stilt_syntax::ast::{self, AstNode};

use crate::decls::{Lookup, Queried};
use crate::hir::{DeclKind, FnDecl, ItemHir, Param, Ty};
use crate::lower::module_hir;

pub mod layout;
mod messages;
mod symbols;

use layout::Refusal;
pub use layout::{Form, Layout, Member, WIDEST_ADDRESS, is_c, is_c_record, layout};
pub use messages::unheld;
pub use symbols::symbol_errors;

/// Whether a foreign function takes a value of type `t`, or gives one as its result
/// (c.types-c-takes): what C holds but a record, whose address it takes, and `()` as a result
/// only.
fn c_takes(decls: &dyn Lookup, t: &Ty, result: bool) -> bool {
    match t {
        Ty::Tuple(ts) => result && ts.is_empty(),
        _ => !layout::is_record(decls, t) && layout(decls, t, WIDEST_ADDRESS).is_some(),
    }
}

/// What a file's foreign functions give the checks of the program. It holds no tree, as
/// [`crate::exports::FileExports`] doesn't.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FileForeign {
    /// The errors of each one's signature and symbol, in the order they are written.
    pub errors: Vec<Diagnostic>,
    /// The symbol of each one without an error, which c.foreign-symbols compares across the
    /// package.
    pub symbols: Vec<symbols::Declared>,
}

/// The foreign functions of a file.
#[salsa::tracked(returns(ref))]
pub fn file_foreign(db: &dyn Db, program: Program, file: SourceFile) -> FileForeign {
    let module = module_hir(db, program, file);
    let resolved = |name: &str| {
        module.items.iter().find_map(|item| match item {
            ItemHir::Decl(d) => match &d.kind {
                DeclKind::Fn(f) if f.foreign && f.name.as_str() == name => Some(f),
                _ => None,
            },
            _ => None,
        })
    };
    let tree = stilt_db::parse(db, file).tree();
    let types = Types {
        decls: &Queried { db, program },
        module: module.name.as_str(),
        tree: &tree,
    };
    let mut found = FileForeign::default();
    for item in tree.items() {
        let ast::Item::Fn(f) = item else { continue };
        if !f.is_foreign() {
            continue;
        }
        let decl = f.name().and_then(|n| resolved(&n.text()));
        let mut errors = signature(&types, &f, decl);
        errors.extend(symbols::refused(&f));
        if errors.is_empty() {
            found.symbols.extend(symbols::declared(&f, decl));
        }
        found.errors.append(&mut errors);
    }
    found
}

/// What the error of a type in a signature is written from.
struct Types<'a> {
    decls: &'a dyn Lookup,
    /// The module's name, and its tree.
    module: &'a str,
    tree: &'a ast::SourceFile,
}

impl Types<'_> {
    /// c.types-c-takes: the error of the type `t`, written as `ty`, that C can't take, or give
    /// when it is a `result`.
    fn refused(&self, ty: &ast::Type, t: &Ty, result: bool) -> Diagnostic {
        let at = ty.syntax().text_range();
        if layout::is_record(self.decls, t) {
            return self.by_itself(at, result);
        }
        let mut pointed = t;
        while let Ty::Con(item, args) = pointed
            && let [inner] = args.as_slice()
            && is_c(item, "Ptr")
        {
            pointed = inner;
        }
        if let Refusal::Field(record, field, ty) = layout::refusal(self.decls, pointed) {
            let (message, help) = unheld(self.decls, pointed);
            let d = error(at, &message).with_help(help);
            let written = (record.home.as_str() == self.module)
                .then(|| self.field(record.name.as_str(), field.as_str()))
                .flatten();
            return match written {
                Some(at) => d.with_note(at, messages::a(&messages::shown(&ty))),
                None => d,
            };
        }
        error(
            at,
            if result {
                "C can't give this type: a foreign function returns an integer, a float, `bool`, \
                 a `c.Ptr`, a `c.Str` or `()`"
            } else {
                "C can't take this type: a foreign function takes an integer, a float, `bool`, a \
                 `c.Ptr` or a `c.Str`"
            },
        )
    }

    /// The error of a record where C takes its address, with the fix that takes it where the
    /// module names `std.c`.
    fn by_itself(&self, at: TextRange, result: bool) -> Diagnostic {
        let verb = if result { "gives" } else { "takes" };
        let d = error(at, &format!("C {verb} a record's address, not the record")).with_help(
            "When the C function has the struct itself in its signature, write a C function that \
             takes its address, and link it.",
        );
        let named = (self.tree.items()).any(|item| {
            matches!(item, ast::Item::Use(u) if !u.is_meta()
                && u.path().is_some_and(|p| p.syntax().text() == "std.c"))
        });
        if !named {
            return d;
        }
        let edits = vec![
            Edit::insert(at.start(), "c.Ptr<"),
            Edit::insert(at.end(), ">"),
        ];
        d.with_fix(Fix::new("take the address", edits))
    }

    /// Where the module writes the type of the field `field` of its record `record`.
    fn field(&self, record: &str, field: &str) -> Option<TextRange> {
        let def = self.tree.items().find_map(|item| match item {
            ast::Item::TypeDecl(t) if t.name().is_some_and(|n| n.text() == record) => t.def(),
            _ => None,
        })?;
        let ast::TypeDef::RecordDef(def) = def else {
            return None;
        };
        let field = (def.fields()).find(|f| f.name().is_some_and(|n| n.text() == field))?;
        Some(field.ty()?.syntax().text_range())
    }
}

fn error(range: TextRange, message: &str) -> Diagnostic {
    Diagnostic::new(codes::E0353, range, message)
}

/// c.foreign-functions's errors of `f`'s generics, receiver, modes and row, and c.types-c-takes's
/// of its types, which `decl` gives as they resolve.
fn signature(types: &Types<'_>, f: &ast::Fn, decl: Option<&FnDecl>) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    for g in f.generic_list().iter().flat_map(ast::GenericList::generics) {
        if let Some(name) = g.name() {
            let message = "a foreign function takes no type, value or row parameter";
            found.push(error(name.syntax().text_range(), message));
        }
    }
    let declared = decl.map_or(&[][..], |d| &d.params[..]);
    if let Some(list) = f.param_list() {
        if let Some(token) = list.self_param().and_then(|s| s.self_token()) {
            found.push(error(
                token.text_range(),
                "a foreign function takes no receiver",
            ));
        }
        let own = declared.iter().filter(|p| matches!(p, Param::Param(..)));
        for (p, d) in list.params().zip(own) {
            found.extend(param(types, &p, d));
        }
    }
    if let (Some(ret), Some(Some(t))) = (f.ret_type(), decl.map(|d| d.ret.as_ref()))
        && let Some(ty) = ret.ty()
        && (ret.is_inout() || !c_takes(types.decls, t, true))
    {
        found.push(types.refused(&ty, t, true));
    }
    for e in f.row().iter().flat_map(ast::Row::elements) {
        if !matches!(e, ast::RowElem::RowIo(_)) {
            let message = "a foreign function may perform `io`, and no other effect";
            found.push(error(e.syntax().text_range(), message));
        }
    }
    found
}

/// A parameter's error: at its name for a mode C can't pass, and at its type for a type it
/// can't take.
fn param(types: &Types<'_>, p: &ast::Param, declared: &Param) -> Option<Diagnostic> {
    let at_name = |message: &str| p.name().map(|n| error(n.syntax().text_range(), message));
    if p.inout_token().is_some() {
        return at_name("C can't give back an `inout` parameter");
    }
    if p.is_escaping() {
        return at_name("C can't take an `escaping` parameter");
    }
    let Param::Param(_, t, _) = declared else {
        return None;
    };
    let ty = p.ty()?;
    (!c_takes(types.decls, t, false)).then(|| types.refused(&ty, t, false))
}
