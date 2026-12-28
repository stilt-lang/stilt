//! Where a template or a quote writes a name of its expansion (macros.hygiene), which
//! `stilt migrate` rewrites there (editions.migrate).

use super::Name;

/// The template or the quote that writes a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Writer {
    /// The template of an arm of a pattern macro: the macro, and the arm's index.
    Template(Name, u32),
    /// A quote, by its text, its blanks each one space. Quotes of one text are one writer.
    Quote(Name),
}

/// Where a template or a quote writes a name. It holds no position of a file, so that an edit
/// outside the macro leaves the bodies that use it as they were.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Source {
    /// The module that holds the template or the quote.
    pub module: Name,
    /// The template or the quote.
    pub by: Writer,
    /// Which of its tokens the name is: its offset in the template's text, or its index among the
    /// quote's tokens.
    pub token: u32,
}
