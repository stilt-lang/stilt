//! The order in which a program's diagnostics are listed: a cause before what it may have caused
//! (errors.order).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;

use stilt_db::{Database, Program, SourceFile};
use stilt_diag::{Code, codes};
use stilt_hir::FileDiagnostic;
use stilt_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

/// A declaration with diagnostics: the lines from the one on which it starts up to the next
/// declaration. Those that start on one line count as one, and so do the lines before a
/// declaration that belong to none: its doc comments, or the header of its block.
struct Declaration {
    /// What it declares.
    names: Vec<String>,
    /// The words of its text.
    words: HashSet<String>,
    found: Vec<FileDiagnostic>,
}

/// `found`, each declaration's diagnostics after those of the declarations it names, and otherwise
/// by file, position and code. Those of a manifest come first.
pub(super) fn sorted(
    db: &Database,
    program: Program,
    mut found: Vec<FileDiagnostic>,
) -> Vec<FileDiagnostic> {
    found.sort_by(|a, b| {
        let key = |d: &FileDiagnostic| {
            (
                d.file.path(db),
                d.diagnostic.range.start(),
                d.diagnostic.code,
            )
        };
        key(a).cmp(&key(b))
    });
    if found.len() < 2 {
        return found;
    }
    let files: HashSet<SourceFile> = program.files(db).iter().copied().collect();
    let (found, mut listed): (Vec<_>, Vec<_>) =
        found.into_iter().partition(|d| files.contains(&d.file));
    let mut all = Vec::new();
    for group in found.chunk_by(|a, b| a.file == b.file) {
        add_declarations(db, group, &mut all);
    }
    for i in causes_first(&all) {
        listed.append(&mut all[i].found);
    }
    listed
}

/// The indexes of `all`, each after those of the declarations it names. In a cycle, the first one
/// met comes last.
fn causes_first(all: &[Declaration]) -> Vec<usize> {
    let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, d) in all.iter().enumerate() {
        for name in &d.names {
            by_name.entry(name).or_default().push(i);
        }
    }
    // The declarations that one names, the first at the end, where it is taken from.
    let causes = |i: usize| {
        let mut named: Vec<usize> = (all[i].words.iter())
            .filter_map(|w| by_name.get(w.as_str()))
            .flatten()
            .copied()
            .collect();
        named.sort_unstable_by(|a, b| b.cmp(a));
        named
    };
    let mut met = vec![false; all.len()];
    let mut order = Vec::with_capacity(all.len());
    for first in 0..all.len() {
        if std::mem::replace(&mut met[first], true) {
            continue;
        }
        let mut open = vec![(first, causes(first))];
        while let Some((i, left)) = open.last_mut() {
            match left.pop() {
                Some(cause) if std::mem::replace(&mut met[cause], true) => {}
                Some(cause) => open.push((cause, causes(cause))),
                None => {
                    order.push(*i);
                    open.pop();
                }
            }
        }
    }
    order
}

/// Adds to `all` the declarations of a file that have some of `found`, its diagnostics in order.
fn add_declarations(db: &Database, found: &[FileDiagnostic], all: &mut Vec<Declaration>) {
    let file = found[0].file;
    let text = super::text(db, file);
    let broken = found.iter().filter(|d| is_syntax_error(d.diagnostic.code));
    let mut starts = Starts {
        lines: std::iter::once(0)
            .chain(text.match_indices('\n').map(|(at, _)| at + 1))
            .collect(),
        broken: broken.map(|d| d.diagnostic.range.start().into()).collect(),
        named: BTreeMap::from([(0, Vec::new())]),
    };
    starts.add(&stilt_db::parse(db, file).syntax(), 0);
    let extent = |d: &FileDiagnostic| starts.extent(d.diagnostic.range.start().into());
    for group in found.chunk_by(|a, b| extent(a) == extent(b)) {
        let extent = extent(&group[0]);
        let end = extent.end.min(text.len());
        all.push(Declaration {
            names: starts.named[&extent.start].clone(),
            words: words(&text[extent.start..end]).map(str::to_owned).collect(),
            found: group.to_vec(),
        });
    }
}

/// Where the declarations of a file start.
struct Starts {
    /// The offset of each line.
    lines: Vec<usize>,
    /// The offsets of the syntax errors.
    broken: Vec<usize>,
    /// The offset of the line on which each starts, with what is declared there.
    named: BTreeMap<usize, Vec<String>>,
}

impl Starts {
    /// The index of the line of an offset.
    fn line(&self, at: usize) -> usize {
        self.lines.partition_point(|&start| start <= at) - 1
    }

    /// The span of the declaration that holds an offset. The last one's has no end.
    fn extent(&self, at: usize) -> Range<usize> {
        let start = self.named.range(..=at).next_back();
        let next = self.named.range(at + 1..).next();
        start.map_or(0, |(&s, _)| s)..next.map_or(usize::MAX, |(&s, _)| s)
    }

    /// Whether a syntax error lies on the lines from the one that starts at `start` to the line
    /// `last`.
    fn breaks(&self, start: usize, last: usize) -> bool {
        let end = self.lines.get(last + 1).copied().unwrap_or(usize::MAX);
        self.broken.iter().any(|at| (start..end).contains(at))
    }

    /// Adds the declarations that are children of `parent`, and their members. `line` is the
    /// first line after what comes before them. An item with a syntax error counts as one, its
    /// doc comments and members included.
    fn add(&mut self, parent: &SyntaxNode, mut line: usize) {
        for node in parent.children().filter(|n| is_declaration(n.kind())) {
            let Some(first) = first_token(&node) else {
                continue;
            };
            let first = self.line(first.text_range().start().into());
            let last = self.line(usize::from(node.text_range().end()).saturating_sub(1));
            let (gap, first) = (self.lines[line.min(first)], self.lines[first]);
            line = last + 1;
            let name = node.children().find(|n| n.kind() == SyntaxKind::NAME);
            let name = name.map(|n| n.text().to_string().trim().to_owned());
            if self.breaks(gap, last) {
                self.named.entry(gap).or_default().extend(name);
                continue;
            }
            self.named.entry(gap).or_default();
            self.named.entry(first).or_default().extend(name);
            let block = (node.children_with_tokens()).find(|e| e.kind() == SyntaxKind::L_CURLY);
            if let Some(block) = block {
                let open = self.line(block.text_range().start().into());
                self.add(&node, open + 1);
            }
        }
    }
}

/// Whether a code is that of a syntax error, which a part of a file reports alone
/// (errors.part-reports).
fn is_syntax_error(code: Code) -> bool {
    code < codes::E0200
}

/// Whether a node is an item, one that holds only an error included, or a member of an impl or
/// a trait.
fn is_declaration(kind: SyntaxKind) -> bool {
    use SyntaxKind::{CONST, EFFECT, ERROR, FN, IMPL, SYNTAX, TEST, TRAIT, TYPE_DECL, USE};
    matches!(
        kind,
        USE | FN | TYPE_DECL | TRAIT | CONST | TEST | IMPL | SYNTAX | EFFECT | ERROR
    )
}

/// The first token of a declaration after its doc comments.
fn first_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter(|e| e.kind() != SyntaxKind::DOCS && !e.kind().is_trivia())
        .find_map(|e| match e {
            SyntaxElement::Node(n) => n.first_token(),
            SyntaxElement::Token(t) => Some(t),
        })
}

/// The words of a text: its longest runs of letters, digits and `_`.
fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
}
