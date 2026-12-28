//! The files of the Unicode Character Database, which the repository doesn't hold. They are
//! fetched from unicode.org into Cargo's directory for the files of tests, and checked against
//! `digests.txt`, which also holds the digest of the tables that each version's files give.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use stilt_pkg::toolchain::{download, sha256};

use crate::data::{Database, FILES};
use crate::pack::Tables;

/// The name that `digests.txt` gives a version's tables.
const TABLES: &str = "tables";

fn digests() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/unicode_tables/digests.txt")
}

/// The digest that `digests.txt` gives `name`, of `version`.
fn recorded(version: &str, name: &str) -> Option<String> {
    let text = fs::read_to_string(digests()).expect("digests.txt");
    let prefix = format!("{version} {name} ");
    (text.lines())
        .find_map(|line| line.strip_prefix(&prefix))
        .map(str::to_owned)
}

/// The digest of a line for each table: its name, then its numbers.
fn digest(tables: &Tables) -> String {
    let mut lines = String::new();
    for (name, numbers) in &tables.numbers {
        lines += name;
        for n in numbers {
            let _ = write!(lines, " {n}");
        }
        lines.push('\n');
    }
    sha256(lines.as_bytes())
}

/// Whether `tables` are those that the database's files gave when they were written.
pub(crate) fn gave(tables: &Tables) -> bool {
    recorded(&tables.version, TABLES) == Some(digest(tables))
}

/// Records in `digests.txt` that the database's files give `tables`.
pub(crate) fn record(tables: &Tables) {
    let text = fs::read_to_string(digests()).expect("digests.txt");
    let prefix = format!("{} {TABLES} ", tables.version);
    let kept = text.lines().filter(|line| !line.starts_with(&prefix));
    let mut lines: Vec<String> = kept.map(str::to_owned).collect();
    lines.push(format!("{prefix}{}", digest(tables)));
    // The comment stays first, and the versions in order.
    let comment = lines.iter().take_while(|l| l.starts_with('#')).count();
    lines[comment..].sort();
    fs::write(digests(), lines.join("\n") + "\n").expect("digests.txt written");
}

/// The database of `version`, whose files are fetched unless an earlier run left them.
///
/// # Errors
///
/// Fails when a file can't be fetched, or isn't the one whose digest `digests.txt` holds. When
/// it holds none, the message gives the lines to add.
pub(crate) fn fetched(version: &str) -> Result<Database, String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("unicode")
        .join(version);
    fs::create_dir_all(&dir).map_err(|e| format!("cannot write {}: {e}", dir.display()))?;
    let mut unknown = String::new();
    for name in FILES {
        let path = dir.join(name);
        let wanted = recorded(version, name);
        if wanted.is_some() && fs::read(&path).ok().map(|bytes| sha256(&bytes)) == wanted {
            continue;
        }
        let url = format!("https://www.unicode.org/Public/{version}/ucd/{name}");
        let bytes = download(&url).map_err(|e| format!("cannot fetch {url}: {e}"))?;
        let found = sha256(&bytes);
        match wanted {
            None => {
                let _ = write!(unknown, "\n{version} {name} {found}");
            }
            Some(wanted) if wanted != found => {
                return Err(format!("{url} has the SHA-256 {found}, not {wanted}"));
            }
            Some(_) => fs::write(&path, &bytes)
                .map_err(|e| format!("cannot write {}: {e}", path.display()))?,
        }
    }
    if !unknown.is_empty() {
        return Err(format!(
            "no digest of the files of Unicode {version} is known. Look at the files, then add \
             these lines to {}:{unknown}",
            digests().display()
        ));
    }
    Ok(Database::read(version, |name| {
        fs::read_to_string(dir.join(name)).expect("a file of the database")
    }))
}
