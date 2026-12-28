//! The tables of `std/text.lt`, each run of scalar values one number, so that they are short to
//! read, as every program that imports the module reads them:
//!
//! - a property's runs are `first << 22 | (last - first) << 1 | step - 1`, the step 1 or 2;
//! - a case mapping's are `first << 42 | (last - first) << 22 | (step - 1) << 21 | add + 2^20`,
//!   with what the run's scalar values add to become their mapping;
//! - the scalar values that a mapping makes several are in a table of their own, with the three
//!   that each becomes, `a << 42 | b << 21 | c`, 0 for none, in a table beside it.
//!
//! Each table is in order of scalar value.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::data::Data;

/// The line after which the file holds only its tables.
const MARK: &str = "// The tables, which `compiler/stilt-db/tests/unicode_tables.rs` writes";

/// What stands before and after the version in the line of the function that gives it.
const NAMED: (&str, &str) = ("pub fn unicode_version() -> str { \"", "\" }");

/// What stands before the version in that function's example.
const EXAMPLE: &str = "/// ex: unicode_version() == \"";

/// The tables of a `std/text.lt`, by their names in its order, and the version of Unicode that
/// it says they hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Tables {
    pub(crate) version: String,
    pub(crate) numbers: Vec<(String, Vec<i64>)>,
}

/// Runs of `(first, last, step)` that hold exactly the scalar values of `held`, given in order.
pub(crate) fn runs(held: impl IntoIterator<Item = char>) -> Vec<i64> {
    let mut found: Vec<[i64; 3]> = Vec::new();
    let mut open: Option<[i64; 3]> = None;
    for x in held.into_iter().map(|c| i64::from(u32::from(c))) {
        open = Some(match open {
            Some([first, last, 0]) if x - last <= 2 => [first, x, x - last],
            Some([first, last, step]) if step != 0 && x - last == step => [first, x, step],
            Some(run) => {
                found.push(run);
                [x, x, 0]
            }
            None => [x, x, 0],
        });
    }
    found.extend(open);
    (found.into_iter())
        .map(|[first, last, step]| first << 22 | (last - first) << 1 | (step.max(1) - 1))
        .collect()
}

/// The runs of the scalar values that `map` maps to one other, the scalar values that it maps to
/// several, and the three each of those becomes.
fn case(map: &BTreeMap<char, Vec<char>>) -> [Vec<i64>; 3] {
    let mut found: Vec<[i64; 4]> = Vec::new();
    let mut more = Vec::new();
    let mut becomes = Vec::new();
    for (&c, to) in map {
        let x = i64::from(u32::from(c));
        if let [one] = to.as_slice() {
            let add = i64::from(u32::from(*one)) - x;
            match found.last_mut() {
                Some(run @ [_, _, 0, _]) if run[3] == add && x - run[1] <= 2 => {
                    run[2] = x - run[1];
                    run[1] = x;
                }
                Some(run) if run[3] == add && run[2] != 0 && x - run[1] == run[2] => {
                    run[1] = x;
                }
                _ => found.push([x, x, 0, add]),
            }
        } else {
            assert!(to.len() <= 3, "{c:?} maps to more than three");
            let to = |k: usize| to.get(k).map_or(0, |&s| i64::from(u32::from(s)));
            more.push(x);
            becomes.push(to(0) << 42 | to(1) << 21 | to(2));
        }
    }
    let runs = (found.into_iter())
        .map(|[first, last, step, add]| {
            assert!(
                add.abs() < 1 << 20 && last - first < 1 << 20,
                "a run that doesn't fit"
            );
            first << 42 | (last - first) << 22 | (step.max(1) - 1) << 21 | (add + (1 << 20))
        })
        .collect();
    [runs, more, becomes]
}

impl Tables {
    /// The tables that hold `data`.
    pub(crate) fn of(data: &Data) -> Self {
        let mut numbers: Vec<(String, Vec<i64>)> = (data.properties.iter())
            .map(|(name, held)| ((*name).to_owned(), runs(held.iter().copied())))
            .collect();
        for (name, map) in &data.mappings {
            let [runs, more, becomes] = case(map);
            numbers.push(((*name).to_owned(), runs));
            numbers.push((format!("{name}_MORE"), more));
            numbers.push((format!("{name}_TO"), becomes));
        }
        Self {
            version: data.version.clone(),
            numbers,
        }
    }

    /// The tables that `text`, a `std/text.lt`, holds.
    pub(crate) fn held(text: &str) -> Self {
        let version = (text.lines())
            .find_map(|line| line.strip_prefix(NAMED.0)?.strip_suffix(NAMED.1))
            .expect("unicode_version()");
        let tail = text.split_once(MARK).map_or("", |(_, tail)| tail);
        let mut numbers = Vec::new();
        for part in tail.split("const ").skip(1) {
            let (name, rest) = part.split_once(':').unwrap_or_default();
            let body = rest.split_once('[').map_or("", |(_, b)| b);
            let body = body.split_once(']').map_or("", |(b, _)| b);
            let table = (body.split(',').map(str::trim))
                .filter(|n| !n.is_empty())
                .map(|n| {
                    n.parse()
                        .unwrap_or_else(|_| panic!("{name}: {n} is no number"))
                })
                .collect();
            numbers.push((name.to_owned(), table));
        }
        Self {
            version: version.to_owned(),
            numbers,
        }
    }

    /// `text`, a `std/text.lt`, with these tables and their version in the place of its own, each
    /// number on a line of its own, which `stilt fmt` then fills.
    pub(crate) fn written(&self, text: &str) -> String {
        let version = &self.version;
        let head = text.split_once(MARK).map_or(text, |(head, _)| head);
        let mut out = String::new();
        for line in head.trim_end().lines() {
            let _ = if line.starts_with(NAMED.0) {
                writeln!(out, "{}{version}{}", NAMED.0, NAMED.1)
            } else if line.starts_with(EXAMPLE) {
                writeln!(out, "{EXAMPLE}{version}\"")
            } else {
                writeln!(out, "{line}")
            };
        }
        let _ = writeln!(
            out,
            "\n{MARK} from Unicode {version}.\n// Each run is one number, as that file writes them."
        );
        for (name, numbers) in &self.numbers {
            let _ = writeln!(out, "\nconst {name}: List<i64> = [");
            for n in numbers {
                let _ = writeln!(out, "  {n},");
            }
            out.push_str("]\n");
        }
        out
    }
}
