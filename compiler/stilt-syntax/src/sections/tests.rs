//! Tests that reading a stretch in windows gives what reading the whole of it gives, and costs
//! in proportion to what it reads.

use std::cell::Cell;

use super::*;

/// What reading `text` gives, with each stretch's first window `first` lines long, in a form
/// that compares.
fn reading(text: &str, first: usize) -> String {
    let r = read_in_windows(text, first);
    format!(
        "{:?}\n{:?}\n{:?}\n{:?}\n{:?}",
        r.lexed, r.tokens, r.parts, r.reports, r.comments
    )
}

/// Lines that break a part, resume reading, nest, lex with an error, hold doc comments and
/// examples, and continue the line before them.
const LINES: [&str; 40] = [
    "impl<C: Collection<",
    "fn f() {",
    "}",
    "fn g(",
    ")",
    "/// ex: 1 +",
    "/// doc",
    "/// ex: f(1) == 2",
    "x::<",
    "a::b",
    "Shape::Circle(r)",
    "type S = { b: ::",
    "let s = \"open",
    "let t = \"a{x\"",
    "pub fn h() -> i64 { 1 }",
    "",
    "// comment",
    "// let x = 1",
    "x?.y ?? z",
    "use a.b",
    "meta use c",
    "Map<str, List<i64>>",
    "f(a >> b, c)",
    "const X = ",
    "test \"t\" {",
    "  match x { 1 -> 2, _ -> 3 }",
    "  x => y += 1",
    "trait T {",
    "  fn m(&self)",
    "  fn n(self) {",
    "without alloc",
    ".map(|x| x)",
    "else { 0 }",
    "@inline",
    "extern fn c(x: i64)",
    "struct P { x: i64 }",
    "let mut v = 1",
    "effect E {",
    "  a ?",
    "\u{b}",
];

/// The texts of a seeded generator: lines of [`LINES`], as many as 60, each indented or not.
fn texts(count: usize) -> Vec<String> {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = move |below: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        usize::try_from(state % below as u64).unwrap_or(0)
    };
    (0..count)
        .map(|_| {
            let mut text = String::new();
            for _ in 0..next(60) {
                if next(4) == 0 {
                    text.push_str("  ");
                }
                text.push_str(LINES[next(LINES.len())]);
                text.push('\n');
            }
            text
        })
        .collect()
}

#[test]
fn windows_read_what_the_whole_stretch_reads() {
    for text in texts(3000) {
        let whole = reading(&text, usize::MAX);
        for first in [1, 2, 3, 5] {
            assert_eq!(reading(&text, first), whole, "{text}");
        }
    }
}

/// Each line opens a `<` that no newline closes, so that each part runs to the end of the file
/// and reading resumes at every line: each stretch is read as far as its next line, not to the
/// end of the file.
#[test]
fn reading_resumed_at_every_line_costs_in_proportion_to_the_text() {
    let text = "impl<C: Collection<\n".repeat(2000);
    LEXED.with(|n| n.set(0));
    let parse = crate::parse(&text);
    assert_eq!(parse.errors().len(), 2000);
    let lexed = LEXED.with(Cell::get);
    assert!(
        lexed < 20 * text.len(),
        "{lexed} bytes lexed for {}",
        text.len()
    );
}
