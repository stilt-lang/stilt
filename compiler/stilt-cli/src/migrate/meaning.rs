//! What each name of a package names, before `stilt migrate` rewrites it and after. A program whose
//! names change with the edition would run something else, so `migrate` writes nothing then
//! (editions.migrate).

use std::fmt::Write as _;

use stilt_db::{Database, Program, SourceFile};
use stilt_diag::LineIndex;
use stilt_types::dated::Named;

/// What the names of a body name, or none when the body has an error, with where it starts.
type Body = (usize, Option<Vec<Named>>);

/// What the names of a package's files name, in each body of each file.
pub(super) struct Meaning(Vec<Vec<Body>>);

/// What the names of `files` name, as the database holds them.
pub(super) fn of(db: &Database, program: Program, files: &[SourceFile]) -> Meaning {
    let file = |&file: &SourceFile| {
        let starts = stilt_hir::body_starts(db, program, file);
        let body = |(index, start)| {
            let inferred = stilt_types::infer_body(db, program, file, index);
            (start, stilt_types::dated::named(&inferred.body))
        };
        let starts = starts.iter().map(|&s| usize::from(s));
        (0..).zip(starts).map(body).collect()
    };
    Meaning(files.iter().map(file).collect())
}

impl Meaning {
    /// A line for each body in which a name names something else in `after`, the package in the
    /// edition `edition`, at the first of them. `texts` holds each file's path and text before.
    /// A body with an error has none, since the check reports the error.
    pub(super) fn changed(
        &self,
        after: &Self,
        texts: &[(String, String)],
        edition: &str,
    ) -> String {
        let mut out = String::new();
        for ((old, new), (path, text)) in self.0.iter().zip(&after.0).zip(texts) {
            let lines = LineIndex::new(text);
            for ((start, old), (_, new)) in old.iter().zip(new) {
                let (Some(old), Some(new)) = (old, new) else {
                    continue;
                };
                let Some((was, now)) = first_change(old, new) else {
                    continue;
                };
                let at = was.or(old.last()).map_or(0, |n| usize::from(n.at.start()));
                let at = (start + at).try_into().expect("under 4 GB");
                let line = lines.position(text, at).line;
                let name = |n: Option<&Named>| n.map_or("nothing", |n| &*n.path).to_owned();
                let (was, now) = (name(was), name(now));
                let _ = writeln!(
                    out,
                    "{path}:{line}: names {was}, and {now} in edition {edition}"
                );
            }
        }
        out
    }
}

/// The first of the names that name different things, if one does.
fn first_change<'a>(
    old: &'a [Named],
    new: &'a [Named],
) -> Option<(Option<&'a Named>, Option<&'a Named>)> {
    (0..old.len().max(new.len()))
        .map(|i| (old.get(i), new.get(i)))
        .find(|(o, n)| o.map(|n| &n.path) != n.map(|n| &n.path))
}
