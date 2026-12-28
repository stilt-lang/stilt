//! What a later version of Unicode changes of the results of `std.text`, for the notes of the
//! release that moves to it (versions.unicode-kept).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::data::{Data, Database};

/// The functions of `std.text` that read each property's table.
const PROPERTIES: [(&str, &[&str]); 6] = [
    ("is_letter", &["ALPHABETIC"]),
    ("is_upper", &["UPPERCASE"]),
    ("is_lower", &["LOWERCASE"]),
    ("is_numeric", &["NUMERIC"]),
    ("is_whitespace", &["WHITESPACE"]),
    ("is_alphanumeric", &["ALPHABETIC", "NUMERIC"]),
];

/// The scalar values whose results a later version changes.
pub(crate) struct Changes {
    /// Those that the earlier version left unassigned.
    pub(crate) added: BTreeSet<char>,
    /// Those that it assigned, by the function whose result changes.
    pub(crate) earlier: Vec<(&'static str, BTreeSet<char>)>,
}

/// Whether one of the properties `names` holds of `c` in `data`.
fn holds(data: &Data, names: &[&str], c: char) -> bool {
    (data.properties.iter()).any(|(name, held)| names.contains(name) && held.contains(&c))
}

impl Changes {
    pub(crate) fn between(earlier: &Database, later: &Database) -> Self {
        let of = |differs: &dyn Fn(char) -> bool| -> BTreeSet<char> {
            (earlier.assigned.iter().copied())
                .filter(|&c| differs(c))
                .collect()
        };
        let mut found = Vec::new();
        for (i, name) in ["upper", "lower"].into_iter().enumerate() {
            let (from, to) = (&earlier.data.mappings[i].1, &later.data.mappings[i].1);
            found.push((name, of(&|c| from.get(&c) != to.get(&c))));
        }
        for (name, tables) in PROPERTIES {
            let differs = |c| holds(&earlier.data, tables, c) != holds(&later.data, tables, c);
            found.push((name, of(&differs)));
        }
        found.retain(|(_, changed)| !changed.is_empty());
        Self {
            added: later
                .assigned
                .difference(&earlier.assigned)
                .copied()
                .collect(),
            earlier: found,
        }
    }

    /// The part of the release's notes that names both versions and lists what changes.
    pub(crate) fn notes(&self, from: &str, to: &str) -> String {
        let added = self.added.len();
        let mut out = format!(
            "`std.text` holds Unicode {to}; it held {from}. Results change for the characters \
             that {to} adds, {added} of them"
        );
        if self.earlier.is_empty() {
            return out + ", and for no other.\n";
        }
        let _ = writeln!(out, ", and for these that {from} had:\n");
        for (function, changed) in &self.earlier {
            let named: Vec<String> = (changed.iter())
                .map(|&c| format!("U+{:04X}", u32::from(c)))
                .collect();
            let _ = writeln!(out, "- `text.{function}`: {}", named.join(", "));
        }
        out
    }

    /// The Stilt files and documents below `dirs` that name one of the scalar values, itself or
    /// by its escape, so that an expectation in them may change.
    pub(crate) fn named_in(&self, dirs: &[PathBuf]) -> Vec<PathBuf> {
        let changed = |c: char| {
            self.added.contains(&c) || self.earlier.iter().any(|(_, found)| found.contains(&c))
        };
        let mut found = Vec::new();
        for dir in dirs {
            texts(dir, &mut |path, text| {
                if text.chars().chain(escapes(text)).any(changed) {
                    found.push(path.to_owned());
                }
            });
        }
        found.sort();
        found
    }
}

/// The scalar values that the escapes `\u{…}` of `text` name.
fn escapes(text: &str) -> impl Iterator<Item = char> {
    (text.split("\\u{").skip(1))
        .filter_map(|rest| u32::from_str_radix(rest.split_once('}')?.0, 16).ok())
        .filter_map(char::from_u32)
}

/// Gives `read` each `.lt` and `.md` file below `dir`, with its text.
fn texts(dir: &Path, read: &mut dyn FnMut(&Path, &str)) {
    for entry in fs::read_dir(dir).expect("a directory of the repository") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            texts(&path, read);
        } else if path.extension().is_some_and(|e| e == "lt" || e == "md")
            && let Ok(text) = fs::read_to_string(&path)
        {
            read(&path, &text);
        }
    }
}
