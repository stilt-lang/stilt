//! The uses of names that an edition takes from the methods of `std` or gives to them
//! (editions.renames and editions.added-methods), each with what it means in its package's edition,
//! which `stilt migrate` keeps in the newest one (editions.migrate).

use std::sync::Arc;

use stilt_hir::hir::{Name, Source};
use stilt_syntax::TextRange;

use crate::analyses::implicit::walk_code;
use crate::tast::{Callee, Definition, Expr, ExprKind, TypedBody};

/// A use of a name that means something else in a later edition, or that may in another use.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dated {
    /// The name.
    pub name: Name,
    /// Where the user wrote it, or the macro's use, for a name that a template or a quote writes.
    pub at: TextRange,
    /// Where a template or a quote writes it.
    pub source: Option<Arc<Source>>,
    /// What it means.
    pub means: Means,
}

/// What a use of a dated name means in its package's edition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Means {
    /// A method of `std` that a later edition gives this name.
    Renamed(Name),
    /// A trait's method, which a later edition gives to a method of `std`.
    Yielding(Qualified),
    /// What it means in every edition.
    Kept,
}

/// The qualified form of a call of a trait's method (traits.qualified-calls).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Qualified {
    /// The method, as `search.Indexed.index_of`.
    pub path: String,
    /// How the call is written so.
    pub form: Form,
}

/// What writes a call of a trait's method in the qualified form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Form {
    /// These edits, each a span and its text.
    Call(Vec<(TextRange, String)>),
    /// These edits, for a call of the key path that stands at the span, once the key path is
    /// written as the closure that it means (expressions.key-paths). They leave out the closure's
    /// parameter, which goes where the key path starts, after the edits of the calls.
    KeyPath(TextRange, Vec<(TextRange, String)>),
    /// No edit, since a macro writes the name or orders the parts of the call.
    Written,
    /// No edit, since the trait is private to this module (program.visibility).
    Private(Name),
}

/// What a use of a function or of a member names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    /// Where it is, relative to the start of its body.
    pub at: TextRange,
    /// What it names, as `str.index_of` or `search.Indexed.index_of`.
    pub path: String,
}

/// What the functions and the members that a body uses are, in the order they are written, or
/// none for a body with an error. An edition that changes only how the body names them leaves
/// them the same.
#[must_use]
pub fn named(body: &TypedBody) -> Option<Vec<Named>> {
    let Definition::Code(code) = &body.code else {
        return None;
    };
    let mut found = Vec::new();
    let mut add = |e: &Expr| {
        let (item, member) = match &e.kind {
            ExprKind::Callee(c, _) | ExprKind::Call(c, ..) | ExprKind::Project(c, ..) => match c {
                Callee::Function(item) => (item, None),
                Callee::Member(item, m)
                | Callee::TraitMethod(item, m, _)
                | Callee::Operation(item, m) => (item, Some(m)),
            },
            ExprKind::MemberConstant(item, m, _) => (item, Some(m)),
            _ => return,
        };
        let member = member.map(|m| format!(".{m}")).unwrap_or_default();
        let path = match &*item.home {
            "std.prelude" => format!("{}{member}", item.name),
            home => format!("{home}.{}{member}", item.name),
        };
        found.push(Named { at: e.at, path });
    };
    walk_code(code, &mut |_| {}, &mut add);
    Some(found)
}
