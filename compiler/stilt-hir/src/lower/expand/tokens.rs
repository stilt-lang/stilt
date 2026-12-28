//! A use's tokens, each where the user sees it (macros.matching and macros.errors-in-expansions).

use stilt_syntax::ast::{self, AstNode, MacroElem};
use stilt_syntax::text::literal_value;
use stilt_syntax::{SyntaxKind, SyntaxToken, TextRange};

use super::super::Resolver;
use crate::hir::Name;
use crate::macros::bracket_text;
use crate::macros::matching::UseTokens;
use crate::macros::substitute::Tok;

impl Resolver<'_> {
    /// The tokens of a use's groups, brackets included: its group's, then its trailing
    /// block's.
    pub(super) fn use_tokens(&self, groups: &[ast::MacroGroup]) -> UseTokens {
        let mut tokens = Vec::new();
        let mut group_end = 0;
        for (i, g) in groups.iter().enumerate() {
            self.group_tokens(g, &mut tokens);
            if i == 0 {
                group_end = tokens.len().saturating_sub(1);
            }
        }
        UseTokens::new(tokens, group_end)
    }

    /// The names that a pattern's use could bind, as its scope would hold them: each lowercase
    /// name that its arguments write, and each that a string literal among them holds, which
    /// `Text.lex` reads as the user's (macros.failed-uses and macros.tokens-and-code).
    pub(super) fn bindable(&self, groups: &[ast::MacroGroup]) -> Vec<Name> {
        let mut tokens = Vec::new();
        for g in groups {
            self.group_tokens(g, &mut tokens);
        }
        let mut names = Vec::new();
        for t in tokens {
            match t.kind {
                SyntaxKind::LOWER_IDENT => names.push(self.marked(t.text, t.mark)),
                SyntaxKind::STRING => {
                    let value = literal_value(&t.text);
                    names.extend(lower_words(&value).map(Name::from));
                }
                _ => {}
            }
        }
        names
    }

    fn group_tokens(&self, g: &ast::MacroGroup, out: &mut Vec<Tok>) {
        let fallback = self.in_file(g.syntax().text_range());
        let (open_kind, open_text) = bracket_text(g.bracket(), true);
        match g.open() {
            Some(t) => out.push(self.tok(&t)),
            None => out.push(self.made(open_kind, open_text, fallback)),
        }
        for e in g.elements() {
            match e {
                MacroElem::Token(t) => out.push(self.tok(&t)),
                MacroElem::Sep(s) => {
                    let at = self.in_file(s.syntax().text_range());
                    out.push(self.made(SyntaxKind::SEP, ";", at));
                }
                MacroElem::Group(inner) => self.group_tokens(&inner, out),
                // A use holds no fragment or repetition, which only a declaration's patterns
                // and templates write, and its file then has a syntax error.
                MacroElem::Frag(f) => out.push(self.made(
                    SyntaxKind::DOLLAR,
                    "$",
                    self.in_file(f.syntax().text_range()),
                )),
                MacroElem::Rep(r) => out.push(self.made(
                    SyntaxKind::DOLLAR,
                    "$",
                    self.in_file(r.syntax().text_range()),
                )),
            }
        }
        let (close_kind, close_text) = bracket_text(g.bracket(), false);
        if let Some(t) = g.close() {
            out.push(self.tok(&t));
        } else {
            let end = TextRange::empty(fallback.end());
            out.push(self.made(close_kind, close_text, end));
        }
    }

    pub(super) fn tok(&self, t: &SyntaxToken) -> Tok {
        self.made(t.kind(), t.text(), self.in_file(t.text_range()))
    }

    /// A token of the code being resolved, at `range` there.
    pub(super) fn made(&self, kind: SyntaxKind, text: &str, range: TextRange) -> Tok {
        let (at, user) = self.placed(range);
        Tok {
            kind,
            text: Name::from(text),
            at,
            user,
            mark: self.mark_of(range),
        }
    }
}

/// The words of `text` that are identifiers a variable may have (lexical.identifiers).
fn lower_words(text: &str) -> impl Iterator<Item = &str> {
    let in_a_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    text.split(move |c| !in_a_word(c)).filter(|word| {
        let letter = word.chars().find(char::is_ascii_alphabetic);
        !word.starts_with(|c: char| c.is_ascii_digit())
            && letter.is_some_and(|c| c.is_ascii_lowercase())
    })
}
