//! Where the names of a file stand, which the fix that renames a declaration edits: the one fix
//! of a syntax error that reaches past the part that breaks (errors.parts).

use std::cell::OnceCell;
use std::collections::HashMap;

use rowan::TextRange;

use crate::SyntaxKind::{self, *};
use crate::lexer::{self, Position};
use crate::stream;

/// A name where it stands, with the kinds of the tokens before and after it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Place {
    pub(crate) range: TextRange,
    pub(crate) before: SyntaxKind,
    pub(crate) after: SyntaxKind,
}

/// The places of one name, in order.
#[derive(Debug, Default)]
pub(crate) struct Uses {
    pub(crate) places: Vec<Place>,
    /// The first place where a function or a constant declares it.
    pub(crate) declared: Option<TextRange>,
}

/// The places of every name of a text, found in one pass over it when a fix first asks: a scan
/// of the text for each declaration to rename would cost the square of its length.
#[derive(Debug)]
pub(crate) struct Names<'t> {
    text: &'t str,
    uses: OnceCell<HashMap<String, Uses>>,
}

impl<'t> Names<'t> {
    pub(crate) fn new(text: &'t str) -> Self {
        Self {
            text,
            uses: OnceCell::new(),
        }
    }

    /// The places of `name`, if it stands anywhere.
    pub(crate) fn uses(&self, name: &str) -> Option<&Uses> {
        self.uses.get_or_init(|| uses(self.text)).get(name)
    }
}

fn uses(text: &str) -> HashMap<String, Uses> {
    let lexed = lexer::lex(text, Position::START);
    let tokens = stream::stream(text, &lexed, None, false);
    let kind = |i: Option<usize>| i.and_then(|i| tokens.get(i)).map_or(EOF, |t| t.kind);
    let mut found: HashMap<String, Uses> = HashMap::new();
    for (i, token) in tokens.iter().enumerate() {
        if !matches!(token.kind, LOWER_IDENT | UPPER_IDENT) {
            continue;
        }
        let place = Place {
            range: token.range,
            before: kind(i.checked_sub(1)),
            after: kind(i.checked_add(1)),
        };
        let uses = found.entry(text[token.range].to_owned()).or_default();
        if matches!(place.before, FN_KW | CONST_KW) {
            uses.declared.get_or_insert(place.range);
        }
        uses.places.push(place);
    }
    found
}
