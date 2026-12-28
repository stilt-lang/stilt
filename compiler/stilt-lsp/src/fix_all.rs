//! The code action that applies every fix of a file at once.

use std::collections::BTreeMap;

use serde_json::{Value, json};

use crate::convert::{diagnostic, edits};
use crate::text::Lines;
use crate::{Diagnostic, Edit};

/// The kind of the code action that applies every fix of a file at once, which an editor may
/// run on save.
pub(crate) const FIX_ALL: &str = "source.fixAll.stilt";

/// The action that applies, at once, the only fix of each diagnostic of a file that has one,
/// leaving out a fix whose edits overlap those of a fix before it. None when there is none.
pub(crate) fn fix_all(text: &Lines, uri: &str, diagnostics: &[Diagnostic]) -> Option<Value> {
    // The byte past an edit's span, which for an empty edit holds the byte it is written at,
    // counted wide enough for the last byte there can be.
    let past = |e: &Edit| u64::from(e.end).max(u64::from(e.start) + 1);
    // The spans of the fixes taken, by their start, each up to the byte past it.
    let mut spans: BTreeMap<u64, u64> = BTreeMap::new();
    let mut taken: Vec<&Edit> = Vec::new();
    let mut fixed = Vec::new();
    for d in diagnostics.iter().filter(|d| d.fixes.len() == 1) {
        let fix = &d.fixes[0];
        // No span taken overlaps another, so of those that start before the end of an edit, the
        // last one ends last.
        let clashes = fix.edits.iter().any(|e| {
            let before = spans.range(..past(e)).next_back();
            before.is_some_and(|(_, &end)| u64::from(e.start) < end)
        });
        if !clashes {
            for e in &fix.edits {
                take(&mut spans, u64::from(e.start), past(e));
            }
            taken.extend(&fix.edits);
            fixed.push(diagnostic(text, uri, d));
        }
    }
    if fixed.is_empty() {
        return None;
    }
    let all: Vec<Edit> = taken.into_iter().cloned().collect();
    Some(json!({
        "title": "Apply every fix in the file",
        "kind": FIX_ALL,
        "diagnostics": fixed,
        "edit": { "changes": { uri: edits(text, &all) } },
    }))
}

/// Adds the span from `start` to `end` to `spans`, as one with those of the same fix that it
/// overlaps.
fn take(spans: &mut BTreeMap<u64, u64>, mut start: u64, mut end: u64) {
    while let Some((&s, &e)) = spans.range(..end).next_back().filter(|&(_, &e)| start < e) {
        spans.remove(&s);
        (start, end) = (start.min(s), end.max(e));
    }
    spans.insert(start, end);
}

#[cfg(test)]
mod tests {
    use super::fix_all;
    use crate::text::Lines;
    use crate::{Diagnostic, Edit, Fix};

    fn lines(text: &str) -> Lines {
        Lines::new(text.to_owned())
    }

    fn warning(code: &str) -> Diagnostic {
        Diagnostic {
            start: 0,
            end: 3,
            error: false,
            code: code.to_owned(),
            message: "m".to_owned(),
            fixes: Vec::new(),
            notes: Vec::new(),
        }
    }

    #[test]
    fn fixes_at_the_last_byte_there_can_be_clash() {
        let at_end = |code: &str| Diagnostic {
            fixes: vec![Fix {
                title: "f".to_owned(),
                edits: vec![Edit {
                    start: u32::MAX,
                    end: u32::MAX,
                    text: "x".to_owned(),
                }],
            }],
            ..warning(code)
        };
        let all = fix_all(
            &lines("x\n"),
            "file:///a.lt",
            &[at_end("W0001"), at_end("W0002")],
        );
        let all = all.expect("the first fix is taken");
        assert_eq!(all["diagnostics"].as_array().map(Vec::len), Some(1));
    }

    /// Fixes whose edits are drawn at random, some empty and some overlapping others of their own
    /// fix, are taken as comparing each edit with every edit taken before says.
    #[test]
    fn a_fix_is_taken_unless_an_edit_overlaps_one_taken_before() {
        let mut state = 0x9e37_79b9_u32;
        let mut next = move |below: u32| {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state % below
        };
        let past = |e: &Edit| e.end.max(e.start + 1);
        for _ in 0..200 {
            let diagnostics: Vec<Diagnostic> = (0..next(12))
                .map(|_| {
                    let edits = (0..=next(3))
                        .map(|_| {
                            let start = next(60);
                            let (end, text) = (start + next(6), String::new());
                            Edit { start, end, text }
                        })
                        .collect();
                    let title = "f".to_owned();
                    let fixes = vec![Fix { title, edits }];
                    Diagnostic {
                        fixes,
                        ..warning("W0001")
                    }
                })
                .collect();
            let (mut taken, mut count): (Vec<&Edit>, usize) = (Vec::new(), 0);
            for d in &diagnostics {
                let edits = &d.fixes[0].edits;
                let clashes = |e: &Edit| {
                    let clash = |t: &&Edit| e.start < past(t) && t.start < past(e);
                    taken.iter().any(clash)
                };
                if !edits.iter().any(clashes) {
                    taken.extend(edits);
                    count += 1;
                }
            }
            let all = fix_all(&lines(&"x".repeat(80)), "file:///a.lt", &diagnostics);
            let found = all.map_or(0, |a| a["diagnostics"].as_array().map_or(0, Vec::len));
            assert_eq!(found, count);
        }
    }
}
