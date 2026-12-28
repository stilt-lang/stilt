//! `stilt migrate`: moves a package to the newest edition (editions.migrate). It checks the
//! package as it is, rewrites what the newest edition would read otherwise ([`plan`]), writes the
//! edition into the manifest, and checks it again.

mod plan;

use std::fmt::Write as _;
use std::path::Path;

use salsa::Setter as _;
use stilt_db::{Database, Program};
use stilt_pkg::edition;

use crate::report::{self, Report};

/// What `stilt migrate PATH` does, as a report.
pub(crate) fn command(path: &Path) -> Report {
    let mut db = Database::default();
    let report = match crate::packages::load(&db, path) {
        Ok(program) => migrate(&mut db, program),
        Err(message) => Report::refuse(&message),
    };
    crate::end(db);
    report
}

fn migrate(db: &mut Database, program: Program) -> Report {
    let root = program.packages(db).list[0].clone();
    let (Some(manifest), Some(dir)) = (root.manifest, root.dir.clone()) else {
        return Report::refuse("a program without stilt.toml is no package, so it has no edition");
    };
    let name = root.name.clone().unwrap_or_else(|| shown_name(&dir));
    let before = report::check(db, program, false);
    if before.status != 0 {
        return before;
    }
    let newest = edition::newest().name;
    if root.edition == newest {
        return printed(format!("{name}: edition {newest}, the newest\n"));
    }
    let plan = plan::of(db, program, &root);
    for (file, edits) in &plan.edits {
        let new = plan::edited(file.bytes(db), edits);
        if let Err(e) = std::fs::write(dir.join(file.path(db)), &new) {
            return Report::refuse(&format!("cannot write {}: {e}", file.path(db)));
        }
        file.set_bytes(db).to(new);
    }
    let bytes = manifest.bytes(db).clone();
    let written = stilt_pkg::manifest::with_edition(&bytes, newest);
    if let Err(e) = std::fs::write(dir.join("stilt.toml"), &written) {
        return Report::refuse(&format!("cannot write stilt.toml: {e}"));
    }
    manifest.set_bytes(db).to(written);
    set_edition(db, program, newest);
    let rewritten = plan.edits.len();
    let files = if rewritten == 1 { "file" } else { "files" };
    let mut out = plan.report;
    let _ = writeln!(
        out,
        "{name}: edition {} → {newest}, {rewritten} {files} rewritten",
        root.edition
    );
    let after = report::check(db, program, false);
    Report {
        stdout: out,
        stderr: after.stderr,
        status: after.status,
    }
}

/// Reads the root package with the edition `name`.
fn set_edition(db: &mut Database, program: Program, name: &'static str) {
    let mut packages = program.packages(db).clone();
    packages.list[0].edition = name;
    program.set_packages(db).to(packages);
}

fn printed(stdout: String) -> Report {
    Report {
        stdout,
        ..Report::default()
    }
}

/// A package's name as its directory gives it, for a manifest without one.
fn shown_name(dir: &Path) -> String {
    dir.canonicalize()
        .ok()
        .and_then(|d| d.file_name().map(|n| n.to_string_lossy().into_owned()))
        .unwrap_or_else(|| ".".to_owned())
}

#[cfg(test)]
mod tests;
