//! What Unicode says of each scalar value that `std.text` reads: from the files of the Unicode
//! Character Database, or from Rust's `char`.

use std::collections::{BTreeMap, BTreeSet};

/// The files of the database that hold it.
pub(crate) const FILES: [&str; 4] = [
    "DerivedCoreProperties.txt",
    "PropList.txt",
    "SpecialCasing.txt",
    "UnicodeData.txt",
];

/// One version's properties and case mappings, each by the name of its table.
pub(crate) struct Data {
    pub(crate) version: String,
    /// The scalar values that each property holds of.
    pub(crate) properties: [(&'static str, BTreeSet<char>); 5],
    /// What each scalar value becomes, of those that a mapping changes.
    pub(crate) mappings: [(&'static str, BTreeMap<char, Vec<char>>); 2],
}

/// One version of the database: its data, and the scalar values it assigns to a character.
pub(crate) struct Database {
    pub(crate) data: Data,
    pub(crate) assigned: BTreeSet<char>,
}

impl Data {
    /// The data of the Rust that builds this test.
    pub(crate) fn of_rust() -> Self {
        let holding = |p: fn(char) -> bool| ('\0'..=char::MAX).filter(|&c| p(c)).collect();
        let changed = |map: &dyn Fn(char) -> Vec<char>| {
            ('\0'..=char::MAX)
                .map(|c| (c, map(c)))
                .filter(|(c, to)| *to != [*c])
                .collect()
        };
        let (a, b, c) = char::UNICODE_VERSION;
        Self {
            version: format!("{a}.{b}.{c}"),
            properties: [
                ("ALPHABETIC", holding(char::is_alphabetic)),
                ("UPPERCASE", holding(char::is_uppercase)),
                ("LOWERCASE", holding(char::is_lowercase)),
                ("NUMERIC", holding(char::is_numeric)),
                ("WHITESPACE", holding(char::is_whitespace)),
            ],
            mappings: [
                ("UPPER", changed(&|c| c.to_uppercase().collect())),
                ("LOWER", changed(&|c| c.to_lowercase().collect())),
            ],
        }
    }
}

impl Database {
    /// The database of `version`, from the text of each of its [`FILES`].
    pub(crate) fn read(version: &str, file: impl Fn(&str) -> String) -> Self {
        let mut assigned = BTreeSet::new();
        let mut numeric = BTreeSet::new();
        let (mut upper, mut lower) = (BTreeMap::new(), BTreeMap::new());
        let mut first = None;
        for fields in rows(&file("UnicodeData.txt")) {
            // A range of characters of one kind is two rows, its first and its last.
            if fields[1].ends_with(", First>") {
                first = Some(fields[0].clone());
                continue;
            }
            let from = first.take().unwrap_or_else(|| fields[0].clone());
            for c in span(&from, &fields[0]) {
                assigned.insert(c);
                if fields[2].starts_with('N') {
                    numeric.insert(c);
                }
                for (map, to) in [(&mut upper, &fields[12]), (&mut lower, &fields[13])] {
                    if !to.is_empty() {
                        map.insert(c, scalars(to));
                    }
                }
            }
        }
        for fields in rows(&file("SpecialCasing.txt")) {
            // A fifth field is the context or the language that the mapping depends on.
            if fields.get(4).is_some_and(|condition| !condition.is_empty()) {
                continue;
            }
            for c in scalars(&fields[0]) {
                lower.insert(c, scalars(&fields[1]));
                upper.insert(c, scalars(&fields[3]));
            }
        }
        for map in [&mut upper, &mut lower] {
            map.retain(|c, to| *to != [*c]);
        }
        let derived = file("DerivedCoreProperties.txt");
        let data = Data {
            version: version.to_owned(),
            properties: [
                ("ALPHABETIC", having(&derived, "Alphabetic")),
                ("UPPERCASE", having(&derived, "Uppercase")),
                ("LOWERCASE", having(&derived, "Lowercase")),
                ("NUMERIC", numeric),
                ("WHITESPACE", having(&file("PropList.txt"), "White_Space")),
            ],
            mappings: [("UPPER", upper), ("LOWER", lower)],
        };
        Self { data, assigned }
    }
}

/// The rows of a file of the database: their fields between semicolons, without the comments.
fn rows(text: &str) -> impl Iterator<Item = Vec<String>> {
    text.lines()
        .map(|line| line.split('#').next().unwrap_or_default().trim())
        .filter(|line| !line.is_empty())
        .map(|line| line.split(';').map(|f| f.trim().to_owned()).collect())
}

/// The scalar values of the rows of `text` that give `property`.
fn having(text: &str, property: &str) -> BTreeSet<char> {
    rows(text)
        .filter(|fields| fields[1] == property)
        .flat_map(|fields| {
            let (first, last) = fields[0]
                .split_once("..")
                .unwrap_or((&fields[0], &fields[0]));
            span(first, last)
        })
        .collect()
}

fn number(hex: &str) -> u32 {
    u32::from_str_radix(hex, 16).unwrap_or_else(|_| panic!("{hex} is no code point"))
}

/// The scalar values from `first` to `last`, which leaves out the surrogates.
fn span(first: &str, last: &str) -> impl Iterator<Item = char> + use<> {
    (number(first)..=number(last)).filter_map(char::from_u32)
}

/// The scalar values of a field that lists them.
fn scalars(field: &str) -> Vec<char> {
    let one = |hex| char::from_u32(number(hex)).expect("a scalar value");
    field.split_whitespace().map(one).collect()
}
