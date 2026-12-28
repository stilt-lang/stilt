//! The key paths that `stilt migrate` writes as the closures that they mean, since a call of a
//! trait's method in the qualified form has no place in a key path (expressions.key-paths and
//! editions.migrate).

use std::collections::BTreeMap;

use stilt_syntax::{TextRange, TextSize};

use super::plan::Edit;

/// The key paths of a file that hold a call to write in the qualified form, by where they start,
/// each with where it stands and the edits of its calls, from the innermost.
#[derive(Default)]
pub(super) struct Closures(BTreeMap<TextSize, (TextRange, Vec<Vec<Edit>>)>);

impl Closures {
    /// Adds the edits of a call of the key path at `at`. The calls of a key path come in the order
    /// of their names.
    pub(super) fn add(&mut self, at: TextRange, call: Vec<Edit>) {
        let (_, calls) = self.0.entry(at.start()).or_insert((at, Vec::new()));
        calls.push(call);
    }

    /// The edits of all of them. Among those that start at one place, the last is written first.
    pub(super) fn edits(self, text: &str) -> Vec<Edit> {
        if self.0.is_empty() {
            return Vec::new();
        }
        let param = unused(text);
        let closures = self.0.into_values();
        closures
            .flat_map(|(at, calls)| closure(text, at, calls, &param))
            .collect()
    }
}

/// The edits that write the key path at `at` as a closure of the parameter `param`.
fn closure(text: &str, at: TextRange, calls: Vec<Vec<Edit>>, param: &str) -> Vec<Edit> {
    let start = TextRange::empty(at.start());
    let mut edits = Vec::new();
    for call in calls {
        match <[Edit; 2]>::try_from(call) {
            // The call on the parameter itself, which stands nowhere.
            Ok([(_, before), (after, rest)]) if after.start() == at.start() => {
                edits.push((after, format!("{before}{param}{rest}")));
            }
            Ok(call) => {
                if edits.is_empty() {
                    edits.push((start, param.to_owned()));
                }
                edits.extend(call);
            }
            Err(call) => edits.extend(call),
        }
    }
    let (open, close) = if alone(text, at) {
        ("", "")
    } else {
        ("(", ")")
    };
    edits.push((start, format!("{open}|{param}| ")));
    if !close.is_empty() {
        edits.push((TextRange::empty(at.end()), close.to_owned()));
    }
    edits
}

/// Whether the text at `at` is a whole argument or element, where a closure needs no parentheses.
fn alone(text: &str, at: TextRange) -> bool {
    let before = text[..usize::from(at.start())].trim_end();
    let after = text[usize::from(at.end())..].trim_start();
    before.ends_with(['(', '[', ',']) && after.starts_with([')', ']', ','])
}

/// A name that the file writes nowhere: `it`, or `it2` and so on.
fn unused(text: &str) -> String {
    let words: std::collections::HashSet<&str> = text
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .collect();
    let names = std::iter::once("it".to_owned()).chain((2..).map(|n| format!("it{n}")));
    let mut free = names.filter(|n| !words.contains(n.as_str()));
    free.next().expect("the names never end")
}
