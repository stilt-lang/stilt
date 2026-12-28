//! The tables of `std/text.lt` (std.text) hold the data of the version of Unicode that they
//! name, from the files of the Unicode Character Database. No other test needs the network:
//!
//! - the tables are those that the database's files gave, by their digest, and hold what Rust's
//!   `char` does while its version is the same;
//! - they are those of the last release, unless `VERSION` names the next one and it is of
//!   January, which may move them to a later version of Unicode (versions.unicode-kept).
//!
//! `just unicode VERSION` fetches the files of a version, writes the tables from them, and lists
//! the results that change from the version that the tables held.

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, io};

#[path = "unicode_tables/changes.rs"]
mod changes;
#[path = "unicode_tables/data.rs"]
mod data;
#[path = "unicode_tables/files.rs"]
mod files;
#[path = "unicode_tables/pack.rs"]
mod pack;
#[path = "unicode_tables/releases.rs"]
mod releases;

use changes::Changes;
use data::{Data, Database};
use pack::{Tables, runs};
use releases::refusal;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The path of the tables, and the text of their file.
fn file() -> (PathBuf, String) {
    let path = root().join("std/text.lt");
    let text = fs::read_to_string(&path).expect("std/text.lt");
    (path, text)
}

/// Says what a test left out, past the harness, which shows only a failure's output.
fn say(message: &str) {
    let _ = writeln!(io::stderr(), "{message}");
}

#[test]
fn the_tables_are_those_of_the_unicode_they_name() {
    let held = Tables::held(&file().1);
    let version = &held.version;
    let rust = Data::of_rust();
    if rust.version == *version {
        assert!(
            Tables::of(&rust) == held,
            "std/text.lt's tables aren't those of Unicode {version}: run `just unicode {version}`"
        );
    } else {
        say(&format!(
            "std/text.lt holds Unicode {version} and Rust's char {}: checked against the Unicode \
             Character Database's files alone.",
            rust.version
        ));
    }
    assert!(
        files::gave(&held),
        "std/text.lt's tables aren't those that the files of Unicode {version} give: run \
         `just unicode {version}`"
    );
}

#[test]
fn the_tables_change_only_in_a_january_release() {
    let version = fs::read_to_string(root().join("VERSION")).expect("VERSION");
    let tags = releases::git(&["tag", "--list"]).unwrap_or_default();
    let Some(tag) = releases::last(&version, tags.lines()) else {
        let missing = "the checkout has no tag of a release, so nothing compares std/text.lt's \
                       tables with the last release's";
        assert!(
            env::var_os("CI").is_none(),
            "{missing}: check out the tags too"
        );
        return say(&format!("{missing}."));
    };
    let then = releases::git(&["show", &format!("{tag}:std/text.lt")]).expect("its std/text.lt");
    let refused = refusal(
        &version,
        tag,
        &Tables::held(&file().1),
        &Tables::held(&then),
    );
    assert!(refused.is_none(), "{}", refused.unwrap_or_default());
}

#[test]
#[ignore = "fetches the files of the Unicode Character Database"]
fn the_tables_are_those_of_the_database() {
    let held = Tables::held(&file().1);
    let database = files::fetched(&held.version).unwrap_or_else(|e| panic!("{e}"));
    assert!(
        Tables::of(&database.data) == held,
        "std/text.lt's tables aren't those of the database"
    );
}

/// Writes the tables of the version that `STILT_UNICODE` names, or again those of the version
/// that the file holds, and prints what changes between the two.
#[test]
#[ignore = "writes std/text.lt's tables"]
fn write() {
    let (path, text) = file();
    let held = Tables::held(&text).version;
    let version = env::var("STILT_UNICODE").unwrap_or_else(|_| held.clone());
    let database = |version: &str| files::fetched(version).unwrap_or_else(|e| panic!("{e}"));
    let later = database(&version);
    let tables = Tables::of(&later.data);
    if version != held {
        let changes = Changes::between(&database(&held), &later);
        println!("{}", changes.notes(&held, &version));
        println!("Look at what these files expect of a scalar value whose result changes:\n");
        let dirs = ["conformance", "docs", "examples", "std", "tests"].map(|dir| root().join(dir));
        for named in changes.named_in(&dirs) {
            println!(
                "- {}",
                named.strip_prefix(root()).unwrap_or(&named).display()
            );
        }
    }
    fs::write(&path, tables.written(&text)).expect("std/text.lt written");
    files::record(&tables);
}

#[test]
fn runs_hold_exactly_their_scalar_values() {
    let run = |first: i64, last: i64, step: i64| first << 22 | (last - first) << 1 | (step - 1);
    assert_eq!(
        runs(['a', 'c', 'e', 'f', 'g', 'z']),
        [run(0x61, 0x65, 2), run(0x66, 0x67, 1), run(0x7a, 0x7a, 1)]
    );
}

/// A database of a few rows, in the forms that its files write them.
fn small(version: &str, upper: &str) -> Database {
    Database::read(version, |name| match name {
        "UnicodeData.txt" => format!(
            "0049;LATIN CAPITAL LETTER I;Lu;0;L;;;;;N;;;;0069;\n\
                 0069;LATIN SMALL LETTER I;Ll;0;L;;;;;N;;;0049;;0049\n\
                 00DF;LATIN SMALL LETTER SHARP S;Ll;0;L;;;;;N;;;;;\n\
                 0130;LATIN CAPITAL LETTER I WITH DOT ABOVE;Lu;0;L;0049 0307;;;;N;;;;0069;\n\
                 {upper}\n\
                 2167;ROMAN NUMERAL EIGHT;Nl;0;L;<compat> 0056;;;8;N;;;;2177;\n\
                 D800;<Non Private Use High Surrogate, First>;Cs;0;L;;;;;N;;;;;\n\
                 DB7F;<Non Private Use High Surrogate, Last>;Cs;0;L;;;;;N;;;;;\n\
                 20000;<CJK Ideograph Extension B, First>;Lo;0;L;;;;;N;;;;;\n\
                 20002;<CJK Ideograph Extension B, Last>;Lo;0;L;;;;;N;;;;;\n"
        ),
        "SpecialCasing.txt" => "# Unconditional mappings\n\
                 00DF; 00DF; 0053 0073; 0053 0053; # LATIN SMALL LETTER SHARP S\n\
                 0130; 0069 0307; 0130; 0130; # LATIN CAPITAL LETTER I WITH DOT ABOVE\n\
                 # Language-sensitive mappings\n\
                 0069; 0069; 0130; 0130; tr; # LATIN SMALL LETTER I\n"
            .to_owned(),
        "DerivedCoreProperties.txt" => "0069          ; Lowercase # L&       i\n\
                 0049          ; Uppercase # L&       I\n\
                 20000..20002  ; Alphabetic # Lo   [3] CJK\n\
                 0300..036F    ; InCB; Extend # Mn [112]\n"
            .to_owned(),
        _ => "0009..000D    ; White_Space # Cc   [5] <control-0009>..<control-000D>\n\
                 0020          ; Dash # Zs       SPACE\n"
            .to_owned(),
    })
}

const NO_CAPITAL: &str = "0277;LATIN SMALL LETTER CLOSED OMEGA;Ll;0;L;;;;;N;;;;;";
const CAPITAL: &str = "0277;LATIN SMALL LETTER CLOSED OMEGA;Ll;0;L;;;;;N;;;A7DD;;A7DD\n\
                       A7DD;LATIN CAPITAL LETTER CLOSED OMEGA;Lu;0;L;;;;;N;;;;0277;";

#[test]
fn the_database_gives_mappings_without_context_and_properties() {
    let Database { data, assigned } = small("17.0.0", NO_CAPITAL);
    let [(_, upper), (_, lower)] = data.mappings;
    assert_eq!(
        upper,
        BTreeMap::from([('i', vec!['I']), ('ß', vec!['S', 'S'])])
    );
    assert_eq!(
        lower,
        BTreeMap::from([
            ('I', vec!['i']),
            ('İ', vec!['i', '\u{307}']),
            ('Ⅷ', vec!['ⅷ'])
        ])
    );
    let held = data
        .properties
        .map(|(_, held)| held.into_iter().collect::<String>());
    let cjk = "\u{20000}\u{20001}\u{20002}";
    assert_eq!(held, [cjk, "I", "i", "Ⅷ", "\t\n\u{b}\u{c}\r"]);
    assert_eq!(
        assigned.into_iter().collect::<String>(),
        "IißİɷⅧ".to_owned() + cjk
    );
}

#[test]
fn a_later_version_lists_what_it_changes() {
    let changes = Changes::between(&small("17.0.0", NO_CAPITAL), &small("18.0.0", CAPITAL));
    assert_eq!(
        changes.notes("17.0.0", "18.0.0"),
        "`std.text` holds Unicode 18.0.0; it held 17.0.0. Results change for the \
         characters that 18.0.0 adds, 1 of them, and for these that 17.0.0 had:\n\n- `text.upper`: U+0277\n"
    );
}

#[test]
fn a_release_changes_the_tables_in_january_and_to_a_later_unicode() {
    let of = |version: &str, table: i64| Tables {
        version: version.to_owned(),
        numbers: vec![("UPPER".to_owned(), vec![table])],
    };
    let (old, held, new) = (of("16.0.0", 1), of("17.0.0", 2), of("18.0.0", 3));
    // The next release, of January.
    assert_eq!(refusal("2028.1.0\n", "2027.11.0", &new, &held), None);
    assert_eq!(refusal("2028.1.0\n", "2027.11.0", &held, &held), None);
    // A release of another month, and a January's release once it is tagged.
    let refused = "std/text.lt holds Unicode 18.0.0, and release 2027.3.0 held 17.0.0. Only a \
                   January release changes the tables (versions.unicode-kept): restore them, or \
                   wait for 2028.1.0.";
    assert_eq!(
        refusal("2027.5.0", "2027.3.0", &new, &held).as_deref(),
        Some(refused)
    );
    assert_eq!(refusal("2027.10.0", "2027.3.0", &held, &held), None);
    assert!(refusal("2028.1.0", "2028.1.0", &new, &held).is_some());
    // An earlier version, or other tables of the same one, in any release.
    let other = of("17.0.0", 4);
    for version in ["2028.1.0", "2027.5.0"] {
        assert!(refusal(version, "2027.3.0", &old, &held).is_some());
        assert!(refusal(version, "2027.3.0", &other, &held).is_some());
    }
}

#[test]
fn the_last_release_is_the_latest_tag_up_to_the_version() {
    let tags = ["2027.1.0", "2027.11.0", "2027.3.0", "nightly", "2028.1.0"];
    assert_eq!(releases::last("2027.12.0\n", tags), Some("2027.11.0"));
    assert_eq!(releases::last("2028.1.0\n", tags), Some("2028.1.0"));
    assert_eq!(releases::last("2027.1.1\n", tags), Some("2027.1.0"));
    assert_eq!(releases::last("2026.12.0", tags), None);
    assert_eq!(releases::last("2027.1.0", []), None);
}
