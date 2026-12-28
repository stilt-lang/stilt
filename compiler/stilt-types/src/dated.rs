//! The uses of names that an edition takes from the methods of `std` or gives to them
//! (editions.renames and editions.added-methods), each with what it means in its package's edition,
//! which `stilt migrate` keeps in the newest one (editions.migrate).

use std::sync::Arc;

use stilt_hir::hir::{Name, Source};
use stilt_syntax::TextRange;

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
    /// The edits that write the call so, each a span and its text, unless the call has no such
    /// form as it stands, as in a key path.
    pub edits: Option<Vec<(TextRange, String)>>,
}
