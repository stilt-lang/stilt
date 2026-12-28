//! What `stilt migrate` writes in a package's files (editions.migrate), and what it leaves and says
//! so.
//!
//! Every use of a name that a later edition reads otherwise says what it means in the package's own
//! edition. The uses are gathered by the place that writes the name: where the user wrote it, or
//! for a name of an expansion, in the template or the quote. A place whose uses agree is rewritten.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

use stilt_db::{Database, PackageInfo, Program, SourceFile};
use stilt_diag::LineIndex;
use stilt_hir::WrittenName;
use stilt_hir::hir::{Name, Source};
use stilt_pkg::edition;
use stilt_syntax::{TextRange, TextSize};
use stilt_types::dated::{Form, Means, Qualified};

use super::closures::Closures;

/// An edit of a file: the span it replaces, and its text.
pub(super) type Edit = (TextRange, String);

/// What the migration writes and says.
#[derive(Default)]
pub(super) struct Plan {
    /// The edits of each file it rewrites, in the order of the text.
    pub(super) edits: Vec<(SourceFile, Vec<Edit>)>,
    /// A line for each name rewritten, then one for each left.
    pub(super) report: String,
    /// A line for each call that the newest edition would give to another method, and that no edit
    /// keeps. With one, nothing is written.
    pub(super) refused: String,
}

/// A place that writes a name.
struct Site {
    at: TextRange,
    name: Name,
    /// The macro whose template or quote writes it, when one does.
    within: Option<Name>,
    /// What each use of it means, relative to the start of the body of the use.
    uses: Vec<(Means, TextSize)>,
}

/// The places of a file that write a name, by where they start.
type Sites = BTreeMap<TextSize, Site>;

/// What to do with a place that writes a name.
enum Decision {
    /// Nothing: the newest edition reads it as the package's does.
    Keep,
    /// The edits, with what the report says is written.
    Write(Vec<Edit>, String),
    /// The edits of a call in the key path at the span, which becomes a closure, with what the
    /// report says is written.
    Close(TextRange, Vec<Edit>, String),
    /// Nothing, for a reason that the report gives.
    Leave(String),
    /// Nothing, for a reason that the report gives, where the newest edition would run another
    /// method.
    Refuse(String),
}

/// What moving the package `root` to the newest edition writes.
pub(super) fn of(db: &Database, program: Program, root: &PackageInfo) -> Plan {
    let map = stilt_hir::def_map(db, program);
    let mut sites: Vec<Sites> = Vec::new();
    let mut sources: HashMap<Source, Vec<(usize, TextSize)>> = HashMap::new();
    for (i, &file) in root.files.iter().enumerate() {
        let names = map
            .of_file(file)
            .map_or_else(Vec::new, |m| stilt_hir::written_names(db, m.name, file));
        for w in &names {
            let place = (i, w.at.start());
            sources.entry(w.source.clone()).or_default().push(place);
        }
        let takes = |w: &WrittenName| edition::takes(root.edition, &w.name);
        sites.push(names.iter().filter(|w| takes(w)).map(written).collect());
    }
    for (i, &file) in root.files.iter().enumerate() {
        let starts = stilt_hir::body_starts(db, program, file);
        for (index, &start) in (0..).zip(starts) {
            for d in &stilt_types::infer_body(db, program, file, index).body.dated {
                let places = match &d.source {
                    None => vec![(i, d.at.start() + start)],
                    // A template of a dependency keeps its own package's edition.
                    Some(s) => sources.get(&**s).cloned().unwrap_or_default(),
                };
                for (i, at) in places {
                    let site = sites[i].entry(at).or_insert_with(|| Site {
                        at: TextRange::at(at, d.at.len()),
                        name: d.name,
                        within: None,
                        uses: Vec::new(),
                    });
                    site.uses.push((d.means.clone(), start));
                }
            }
        }
    }
    let mut plan = Plan::default();
    let mut left = String::new();
    for (&file, sites) in root.files.iter().zip(&sites) {
        plan.add(db, file, sites.values(), &mut left);
    }
    plan.report.push_str(&left);
    plan
}

/// The place of a name that a template or a quote writes, with no use yet.
fn written(w: &WrittenName) -> (TextSize, Site) {
    let site = Site {
        at: w.at,
        name: w.name,
        within: w.within,
        uses: Vec::new(),
    };
    (w.at.start(), site)
}

impl Plan {
    /// Decides each place of a file, and adds its edits and what the report says of it.
    fn add<'a>(
        &mut self,
        db: &Database,
        file: SourceFile,
        sites: impl Iterator<Item = &'a Site>,
        left: &mut String,
    ) {
        let text = String::from_utf8_lossy(file.bytes(db));
        let lines = LineIndex::new(&text);
        let path = file.path(db);
        let mut edits = Vec::new();
        let mut closures = Closures::default();
        for site in sites {
            let line = lines.position(&text, site.at.start()).line;
            match decide(site, &text) {
                Decision::Keep => {}
                Decision::Write(own, to) => {
                    let _ = writeln!(self.report, "{path}:{line}: {to}, for {}", site.name);
                    edits.extend(own);
                }
                Decision::Close(at, own, to) => {
                    let _ = writeln!(self.report, "{path}:{line}: {to}, for {}", site.name);
                    closures.add(at, own);
                }
                Decision::Leave(why) => {
                    let _ = writeln!(left, "{path}:{line}: {}, not rewritten: {why}", site.name);
                }
                Decision::Refuse(why) => {
                    let _ = writeln!(self.refused, "{path}:{line}: {}: {why}", site.name);
                }
            }
        }
        edits.extend(closures.edits(&text));
        if !edits.is_empty() {
            self.edits.push((file, edits));
        }
    }
}

/// What to do with a place, by what its uses mean.
fn decide(site: &Site, text: &str) -> Decision {
    let Some((first, start)) = site.uses.first() else {
        let user = named(site.within);
        return Decision::Leave(format!("no use of {user} says what it is called on"));
    };
    if site.uses.iter().any(|(means, _)| !agree(means, first)) {
        let user = named(site.within);
        let why = format!("the uses of {user} call it on types that differ");
        let mut traits = site.uses.iter().filter_map(|(means, _)| match means {
            Means::Yielding(q) => Some(&q.path),
            _ => None,
        });
        return match traits.next() {
            Some(path) => Decision::Refuse(format!("{why}, and one names `{path}`")),
            None => Decision::Leave(why),
        };
    }
    // A name that a macro's code makes stands in no text.
    let stands = text.get(std::ops::Range::from(site.at)) == Some(&*site.name);
    match first {
        Means::Kept => Decision::Keep,
        Means::Renamed(to) if stands => {
            Decision::Write(vec![(site.at, to.to_string())], to.to_string())
        }
        Means::Renamed(to) => Decision::Leave(format!("a macro makes the name, now `{to}`")),
        Means::Yielding(q) => qualified(q, *start, site.at, stands.then_some(text)),
    }
}

/// What to do with a call of a trait's method by the name at `name`, in a body that starts at
/// `start` of `text`, if the name stands in it.
fn qualified(q: &Qualified, start: TextSize, name: TextRange, text: Option<&str>) -> Decision {
    let placed = |edits: &[Edit]| -> Vec<Edit> {
        let edits = edits.iter().map(|(at, t)| (*at + start, t.clone()));
        edits.collect()
    };
    let by_hand = |why: &str| Decision::Refuse(format!("{why}, so write it as `{}(…)`", q.path));
    let within = "a comment or a macro's use splits the call";
    let Some(text) = text else {
        return by_hand("a macro writes the call");
    };
    match &q.form {
        Form::Call(edits) => {
            let edits = placed(edits);
            if written_whole(text, &edits, name) {
                Decision::Write(edits, q.path.clone())
            } else {
                by_hand(within)
            }
        }
        Form::KeyPath(at, edits) => {
            let (at, edits) = (*at + start, placed(edits));
            let starts = text.get(usize::from(at.start())..);
            if starts.is_some_and(|t| t.starts_with('.')) && written_whole(text, &edits, name) {
                Decision::Close(at, edits, q.path.clone())
            } else {
                by_hand(within)
            }
        }
        Form::Written => by_hand("a macro writes the call"),
        Form::Private(home) => Decision::Refuse(format!(
            "`{}` is private to module `{home}`, so no other module can name it",
            q.path
        )),
    }
}

/// Whether the text that the edits of a call replace holds only the receiver's parentheses, the
/// call's `.` and its name, and the `(` of its arguments: no comment, which the edits would lose,
/// and no macro's use, whose template writes a part of the call.
fn written_whole(text: &str, edits: &[Edit], name: TextRange) -> bool {
    let only = |from: TextSize, to: TextSize, dot: &str| {
        let between = text.get(usize::from(from)..usize::from(to));
        between.is_some_and(|t| {
            let kept: String = t.chars().filter(|c| !c.is_whitespace()).collect();
            kept.trim_matches(['(', ')']) == dot
        })
    };
    match edits {
        [(ty, _)] => only(ty.end(), name.start(), "."),
        [(before, _), (after, _)] => {
            only(before.start(), before.end(), "")
                && only(after.start(), name.start(), ".")
                && only(name.end(), after.end(), "")
        }
        _ => false,
    }
}

/// Whether two uses of one place mean the same.
fn agree(a: &Means, b: &Means) -> bool {
    match (a, b) {
        (Means::Yielding(a), Means::Yielding(b)) => a.path == b.path,
        _ => a == b,
    }
}

/// The macro that writes a name, as the report names it.
fn named(within: Option<Name>) -> String {
    within.map_or_else(|| "a macro that writes it".to_owned(), |m| format!("{m}!"))
}

/// `text` with its edits, those of a file's names in their order. The calls of a chain start at one
/// place, where the outermost, whose name comes last, is written first.
pub(super) fn edited(text: &[u8], edits: &[Edit]) -> Vec<u8> {
    let mut edits: Vec<(usize, &Edit)> = edits.iter().enumerate().collect();
    edits.sort_by_key(|(i, (at, _))| (at.start(), Reverse(*i)));
    let mut out = Vec::with_capacity(text.len());
    let mut from = 0;
    for (_, (at, new)) in edits {
        out.extend_from_slice(&text[from..usize::from(at.start())]);
        out.extend_from_slice(new.as_bytes());
        from = usize::from(at.end());
    }
    out.extend_from_slice(&text[from..]);
    out
}
