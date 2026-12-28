//! Tests that reading a stretch in windows gives what reading the whole of it gives, and costs
//! in proportion to what it reads.

use std::cell::Cell;

use super::*;
use crate::foreign::LOOKS;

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
const LINES: [&str; 46] = [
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
    "fn Foo() {",
    "  Foo() + bar",
    "const bar = 1",
    "interface Q {",
    "  a: i64,",
    "switch x {",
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
    reads_in_proportion("impl<C: Collection<\n", 2000);
}

/// Each function is longer than the first window, which cuts it before it breaks, at a token that
/// no rule takes or at a form of another language, whose explanation looks through the function:
/// the window grows to hold the function, not the file.
#[test]
fn parts_longer_than_a_window_cost_in_proportion_to_the_text() {
    for breaks in [")", "a::b"] {
        let part = format!("fn f() {{\n{}  {breaks}\n}}\n\n", "  g()\n".repeat(20));
        reads_in_proportion(&part, 300);
    }
}

/// Each part breaks at a form of another language, whose explanation and fix are about the part,
/// or about the places of its name for one that renames it.
#[test]
fn explanations_cost_in_proportion_to_the_text() {
    for part in [
        "use a::b\n",
        "fn f() { a::b }\n",
        "fn Foo() {}\n",
        "const foo = 1\n",
        "interface P { a: i64 }\n",
        "struct P\n",
        "mutating fn f\n",
    ] {
        reads_in_proportion(part, 2000);
    }
}

/// Reads `count` copies of `part`, each of which breaks, and checks that what is lexed, what the
/// explanations look at and what the fixes edit all grow with the text alone.
fn reads_in_proportion(part: &str, count: usize) {
    let text = part.repeat(count);
    LEXED.with(|n| n.set(0));
    LOOKS.with(|n| n.set(0));
    let parse = crate::parse(&text);
    assert_eq!(parse.errors().len(), count, "{part}");
    let edits: usize = (parse.errors().iter())
        .flat_map(|d| &d.fixes)
        .map(|f| f.edits.len())
        .sum();
    let (lexed, looks) = (LEXED.with(Cell::get), LOOKS.with(Cell::get));
    assert!(lexed < 20 * text.len(), "{lexed} bytes lexed: {part}");
    assert!(looks < 20 * text.len(), "{looks} tokens looked at: {part}");
    assert!(edits <= 4 * count, "{edits} edits: {part}");
}

/// A name that two declarations write is renamed everywhere by the fix of the first alone.
#[test]
fn the_first_declaration_of_a_name_renames_every_use() {
    let parse = crate::parse("fn Foo() {}\n\nfn g() { Foo() }\n\nfn Foo() {}\n");
    let edits: Vec<usize> = (parse.errors().iter())
        .map(|d| d.fixes.iter().map(|f| f.edits.len()).sum())
        .collect();
    assert_eq!(edits, [3, 0]);
}

/// The `for` of an impl before it is no part of the header of one that breaks, whose members
/// may be `pub` (errors.broken-blocks).
#[test]
fn an_impl_that_breaks_after_a_traits_impl_keeps_its_pub_members() {
    let broken = "impl S {\n  pub fn a() -> i64 { 1 }\n\n  pub fn b( -> i64 { 1 }\n}\n";
    let alone = crate::parse(broken);
    let after = crate::parse(&format!("impl T for S {{}}\n\n{broken}"));
    let last = |parse: &crate::Parse| {
        let tree = crate::sexp::module(&parse.tree());
        tree[tree.rfind("(impl").expect("an impl")..].to_owned()
    };
    assert!(last(&alone).contains("(pub (fn a () () i64 (row) (block 1)))"));
    assert_eq!(last(&after), last(&alone));
}

/// An expression starts at a token that isn't trivia, so its range is its span: doc comments and
/// the space before a node stand outside it, but for a declaration's.
#[test]
fn an_expression_starts_at_its_first_token() {
    use crate::ast::{AstNode as _, Expr};
    for text in texts(1000) {
        for node in crate::parse(&text).syntax().descendants() {
            let first = node.first_token();
            if Expr::cast(node).is_some() {
                assert!(first.is_some_and(|t| !t.kind().is_trivia()), "{text}");
            }
        }
    }
}
