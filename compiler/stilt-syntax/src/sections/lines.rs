//! The lines of a file where reading resumes after a part that breaks (errors.resuming): those
//! that start with a word that begins a part, and the doc comments just above them.

use rowan::TextSize;

/// The words that begin a part, but for `meta`, which begins one when `use` follows it
/// (macros.meta-use).
const WORDS: [&str; 12] = [
    "use", "impl", "pub", "extern", "fn", "type", "trait", "const", "test", "syntax", "effect",
    "macro",
];

/// The offset where each line of `text` starts.
pub(super) fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

/// The text of line `n`, 1-based, without its newline.
fn line_text<'a>(text: &'a str, lines: &[usize], n: usize) -> &'a str {
    let end = lines.get(n).map_or(text.len(), |&next| next - 1);
    &text[lines[n - 1]..end]
}

/// Whether a line starts, in its first column, with a word that begins a part, as a whole
/// word.
fn starts_part(line: &str) -> bool {
    WORDS.iter().any(|w| starts_with_word(line, w))
        || after_word(line, "meta").is_some_and(|rest| {
            let trimmed = after_blanks(rest);
            trimmed.len() < rest.len() && starts_with_word(trimmed, "use")
        })
}

/// `line` after the spaces and tabs that start it, which are the only whitespace within a line
/// (lexical.whitespace).
fn after_blanks(line: &str) -> &str {
    line.trim_start_matches([' ', '\t'])
}

/// Whether `line` starts with the word `w`, as a whole word.
fn starts_with_word(line: &str, w: &str) -> bool {
    after_word(line, w).is_some()
}

/// The rest of `line` after the word `w` it starts with, as a whole word.
fn after_word<'a>(line: &'a str, w: &str) -> Option<&'a str> {
    line.strip_prefix(w).filter(|rest| {
        !rest
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

/// Whether `line` is a doc comment. A line that starts with another character, such as a
/// vertical tab, holds a lexical error instead, so that reading never resumes before it.
fn is_doc_line(line: &str) -> bool {
    after_blanks(line).starts_with("///")
}

/// The line where reading resumes after a part that breaks: the first line from `low` to
/// `high` that starts with a word that begins a part, or the first of the doc comments just
/// above it.
pub(super) fn resumption(text: &str, lines: &[usize], low: usize, high: usize) -> Option<usize> {
    let found = (low..=high.min(lines.len())).find(|&n| starts_part(line_text(text, lines, n)))?;
    let mut first = found;
    while first > 1 && is_doc_line(line_text(text, lines, first - 1)) {
        first -= 1;
    }
    Some(first)
}

/// The 1-based line of an offset.
pub(super) fn line_of(lines: &[usize], offset: TextSize) -> usize {
    lines.partition_point(|&start| start <= usize::from(offset))
}
