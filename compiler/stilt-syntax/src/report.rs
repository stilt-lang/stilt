//! The diagnostics of syntax errors: what was found and what was expected, in words, and for
//! another language's syntax, the Stilt form (reference/messages.md).

use std::ops::Range;

use stilt_diag::{Diagnostic, codes};

use crate::SyntaxKind::{self, *};
use crate::fixes;
use crate::foreign::{self, Cx};
use crate::lexer::{LexError, Lexed, lexicon};
use crate::names::Names;
use crate::parser::{Expected, ParseError};
use crate::stream::Sig;

/// The diagnostic of a lexical error, with the fix of a `{{`.
pub(crate) fn lexical_error(text: &str, error: &LexError) -> Diagnostic {
    let start = usize::from(error.range.start());
    if let Some(found) = crate::foreign_marks::lexical(text, error.code, start) {
        let d = Diagnostic::new(error.code, error.range, found.message).with_help(found.help);
        return match found.fix {
            Some(fix) => d.with_fix(fix),
            None => d,
        };
    }
    let d = Diagnostic::new(error.code, error.range, error.message.clone());
    if error.code == codes::E0006 && text[start..].starts_with("{{") {
        d.with_fix(fixes::doubled_braces(text, start))
    } else {
        d
    }
}

/// The diagnostic of the first syntax error of a text that is read whole, found at one of
/// `tokens`.
pub(crate) fn grammar_error(
    text: &str,
    lexed: &Lexed,
    tokens: &[Sig],
    error: ParseError,
) -> Diagnostic {
    let part = 0..tokens.len();
    grammar_error_in(text, lexed, tokens, part, error, &Names::new(text))
}

/// The diagnostic of the syntax error at which the part of a file that holds `tokens[part]`
/// breaks, where `names` are the file's.
pub(crate) fn grammar_error_in<'t>(
    text: &'t str,
    lexed: &Lexed,
    tokens: &'t [Sig],
    part: Range<usize>,
    error: ParseError,
    names: &'t Names<'t>,
) -> Diagnostic {
    let index = reported(tokens, error);
    let cx = Cx::new(text, &tokens[part.clone()], index - part.start, names);
    diagnostic(&cx, lexed, tokens[index], error)
}

/// The index of the token that a syntax error is reported at. A doc comment that nothing
/// documents is the error, rather than the token after it.
pub(crate) fn reported(tokens: &[Sig], error: ParseError) -> usize {
    match error.token.checked_sub(1) {
        Some(before) if tokens[before].kind == DOC => before,
        _ => error.token,
    }
}

fn diagnostic(cx: &Cx<'_>, lexed: &Lexed, token: Sig, error: ParseError) -> Diagnostic {
    if let Some(found) = foreign::explain(cx) {
        let d = Diagnostic::new(codes::E0100, token.range, found.message).with_help(found.help);
        return match found.fix {
            Some(fix) => d.with_fix(fix),
            None => d,
        };
    }
    let found = found(cx.text, lexed, token);
    if let Some(fix) = fixes::braced_assignment(cx) {
        let message = format!(
            "unexpected {found}: the body of an arm is an expression, and an assignment is a \
             statement"
        );
        return Diagnostic::new(codes::E0100, token.range, message).with_fix(fix);
    }
    let message = match (token.kind, error.expected.and_then(expected)) {
        (DOC | MISPLACED_DOC, _) => found,
        (_, Some(expected)) => format!("expected {expected}, found {found}"),
        (_, None) => format!("unexpected {found}"),
    };
    Diagnostic::new(codes::E0100, token.range, message)
}

/// What the token at which a part breaks is, in words.
fn found(text: &str, lexed: &Lexed, token: Sig) -> String {
    let spelled = || {
        let raw = lexed.tokens[token.start as usize];
        &text[raw.start as usize..(raw.start + raw.len) as usize]
    };
    match token.kind {
        DOC | MISPLACED_DOC => "a doc comment must come directly before a declaration".to_owned(),
        SEP => "the end of the statement".to_owned(),
        EOF => "the end of the file".to_owned(),
        INT | FLOAT => format!("the number `{}`", spelled().replace('_', "")),
        STRING | STRING_HEAD => "a string".to_owned(),
        STRING_MID | STRING_TAIL | FORMAT => "the rest of a string".to_owned(),
        _ => format!("`{}`", spelled()),
    }
}

/// What the grammar expected, in words: a form, or a token as it is spelled.
fn expected(what: Expected) -> Option<String> {
    match what {
        Expected::Form(form) => Some(form.to_owned()),
        Expected::Token(kind) => spelling(kind).map(|s| format!("`{s}`")),
        Expected::CommaOr(close) => spelling(close).map(|s| format!("`,` or `{s}`")),
    }
}

/// How a token of `kind` is spelled, if every token of the kind is spelled alike.
fn spelling(kind: SyntaxKind) -> Option<&'static str> {
    let words = lexicon::KEYWORDS.iter().chain(&lexicon::CONTEXTUAL);
    (words.chain(&lexicon::PUNCTUATION))
        .find(|(_, k)| *k == kind)
        .map(|(spelled, _)| *spelled)
}
