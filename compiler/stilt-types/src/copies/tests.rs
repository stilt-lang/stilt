//! Tests of when a duplicate body has a fix, and of what the fix gives (docs.duplicate-body-fix).

use stilt_db::Database;

use crate::check;

/// The codes of a program's diagnostics, and the program after the first fix that one of them has.
fn checked(text: &str) -> (Vec<&'static str>, Option<String>) {
    let db = Database::recording();
    let file = stilt_db::source_file(
        &db,
        "main.lt".to_owned(),
        vec!["main".to_owned()],
        text.as_bytes().to_vec(),
    );
    let program = stilt_db::program(&db, vec![file]);
    let found = check(&db, program);
    let codes = found.iter().map(|d| d.diagnostic.code.as_str()).collect();
    let fix = found.iter().find_map(|d| d.diagnostic.fixes.first());
    (codes, fix.map(|f| stilt_diag::apply(text, f)))
}

/// Two copies of a body are one W0302, whose fix leaves a program with no diagnostic that holds
/// `call`.
fn fixed(text: &str, call: &str) {
    let (codes, after) = checked(text);
    assert_eq!(codes, ["W0302"], "{text}");
    let after = after.expect("a fix");
    assert!(after.contains(call), "{after}");
    assert_eq!(checked(&after), (Vec::new(), None), "{after}");
}

/// Two copies of a body are one W0302 without a fix.
fn unfixed(text: &str) {
    assert_eq!(checked(text), (vec!["W0302"], None), "{text}");
}

const SUM: &str = "(n: i64) -> i64 LIMIT{
  if n <= 0 { 0 } else { n * 2 + total_to(n - 1) + n * 3 }
}
";

#[test]
fn a_copy_of_a_function_that_calls_itself_calls_the_first() {
    // The first calls itself and not the later, so it still shrinks after the fix.
    for limit in ["", "without div "] {
        let sum = SUM.replace("LIMIT", limit);
        fixed(
            &format!("fn total_to{sum}\nfn sum_to{sum}"),
            "{ total_to(n) }",
        );
    }
}

#[test]
fn a_first_that_calls_the_later_has_no_fix() {
    // The two would call each other: under `without div`, two E0204, and without it, `div` that
    // neither had (facts.shrinking-recursion).
    for limit in ["", "without div "] {
        let sum = SUM.replace("LIMIT", limit);
        unfixed(&format!("fn sum_to{sum}\nfn total_to{sum}"));
    }
}

#[test]
fn a_first_that_calls_the_later_through_its_trait_has_no_fix() {
    // `l.show()` is the `show` of the impl below, whose calls of itself descend
    // (facts.descending-self-calls).
    let body = "{
    match self {
      Leaf => \".\",
      Node(l, n, r) => \"({l.show()} {n} {n + 1} {n * 2} {r.show()})\",
    }
  }";
    unfixed(&format!(
        "type Tree = | Leaf | Node(Tree, i64, Tree)\n\n\
         impl Tree {{\n  fn text(self) -> str {body}\n}}\n\n\
         impl Show for Tree {{\n  fn show(self) -> str {body}\n}}\n"
    ));
}

#[test]
fn a_type_parameter_that_the_call_gives_keeps_the_fix() {
    let body =
        "{\n  let k = n * 2 + n * 3 + n * 4 + n * 5 + n * 6\n  if k > 9 { None } else { None }\n}";
    fixed(
        &format!(
            "fn a<T: Show>(n: i64) -> Option<T> {body}\n\nfn b<T: Show>(n: i64) -> Option<T> {body}\n"
        ),
        "{ a(n) }",
    );
    let body = "{\n    n * 2 + n * 3 + n * 4 + n * 5 + n * 6 + n * 7\n  }";
    fixed(
        &format!(
            "type Box<T> = {{ x: T }}\n\nimpl<T: Show> Box<T> {{\n  \
             fn a(self, n: i64) -> i64 {body}\n\n  fn b(self, n: i64) -> i64 {body}\n}}\n"
        ),
        "{ Box.a(self, n) }",
    );
}

#[test]
fn a_type_parameter_that_the_body_alone_reads_has_no_fix() {
    // Nothing in `a(n)` says which `T`, so the call would be E0312.
    let body = "{\n  n * T.ONE + n * 3 + n * 4 + n * 5 + n * 6 + n * 7\n}";
    unfixed(&format!(
        "trait Unit {{ const ONE: i64 }}\n\n\
         fn a<T: Unit>(n: i64) -> i64 {body}\n\nfn b<T: Unit>(n: i64) -> i64 {body}\n"
    ));
    // Nor does `Box.a(n)`, for the parameter of the block.
    let body = "{\n    n * 2 + n * 3 + n * 4 + n * 5 + n * 6 + n * 7\n  }";
    unfixed(&format!(
        "type Box<T> = {{ x: T }}\n\nimpl<T: Show> Box<T> {{\n  \
         fn a(n: i64) -> i64 {body}\n\n  fn b(n: i64) -> i64 {body}\n}}\n"
    ));
}
