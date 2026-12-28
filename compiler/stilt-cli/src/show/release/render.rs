//! The performance report as text for people, one function after another with a blank line
//! between two, and as JSON records, one per function and line (builds.performance-report).
//!
//! ```text
//! fn totals<K: Hash + Eq>(rows: List<Row>, key: fn(Row) -> K) -> Map<K, f64>
//!   compiled for: K = str, K = i64
//!   references: 4 operations (lines 12 and 15), 2 copies (line 15)
//!   allocations: 1 list (line 9), 2 appends (line 12)
//!   checks: 3 proved and dropped (bounds, lines 9 and 10; overflow, line 11), 1 kept (missing-key, line 14)
//!   fused: 3 loops into one (line 16)
//! ```

use std::fmt::Write as _;

use serde_json::{Value, json};

use super::allocations::Kind;
use super::costs::Check;
use super::{Compiled, Entry};

/// The entries as text.
pub(super) fn text(entries: &[Entry]) -> String {
    let mut out = String::new();
    for e in entries {
        if !out.is_empty() {
            out.push('\n');
        }
        let _ = writeln!(out, "{}", e.header);
        let _ = writeln!(out, "  {}", compiled(&e.compiled));
        if !e.dictionaries.is_empty() {
            let calls: Vec<String> = (e.dictionaries.iter())
                .map(|(line, reason)| format!("line {line}, {reason}"))
                .collect();
            let _ = writeln!(out, "  dictionaries: {}", calls.join("; "));
        }
        let _ = writeln!(out, "  references: {}", references(&e.costs.references));
        let _ = writeln!(out, "  allocations: {}", allocations(&e.costs.allocations));
        let _ = writeln!(out, "  checks: {}", checks(&e.costs.proved, &e.costs.kept));
        if !e.fused.is_empty() {
            let loops: Vec<String> = (e.fused.iter())
                .map(|at| format!("{} loops into one ({})", at.len(), lines(at)))
                .collect();
            let _ = writeln!(out, "  fused: {}", loops.join("; "));
        }
        if !e.dropped.is_empty() {
            let n = e.dropped.len();
            let s = if n == 1 { "" } else { "s" };
            let _ = writeln!(
                out,
                "  profile: {n} line{s} dropped, as the body changed since"
            );
            for line in &e.dropped {
                let _ = writeln!(out, "    {}", line.text());
            }
        }
    }
    out
}

fn compiled(c: &Compiled) -> String {
    match c {
        Compiled::Unreached => "no instantiation: no root reaches it".to_owned(),
        Compiled::Once => "compiled once".to_owned(),
        Compiled::For(lists) => format!("compiled for: {}", instantiations(lists)),
        Compiled::Kept(lists) if lists.is_empty() => "compiled once with dictionaries".to_owned(),
        Compiled::Kept(lists) => {
            format!(
                "compiled once with dictionaries, called at: {}",
                instantiations(lists)
            )
        }
    }
}

/// Lists of arguments, as in `K = str, K = i64`, each in parentheses when it has several.
fn instantiations(lists: &[Vec<(String, String)>]) -> String {
    let one = |args: &Vec<(String, String)>| {
        let pairs: Vec<String> = args.iter().map(|(n, t)| format!("{n} = {t}")).collect();
        match pairs.as_slice() {
            [single] => single.clone(),
            _ => format!("({})", pairs.join(", ")),
        }
    };
    lists.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// The reference-count operations, by their lines, and the copies among them.
fn references(ops: &[(u32, bool)]) -> String {
    if ops.is_empty() {
        return "none".to_owned();
    }
    let all: Vec<u32> = ops.iter().map(|(l, _)| *l).collect();
    let copies: Vec<u32> = ops.iter().filter(|(_, c)| *c).map(|(l, _)| *l).collect();
    let n = ops.len();
    let mut out = format!("{n} operation{} ({})", plural(n), lines(&all));
    match copies.len() {
        0 => out.push_str(", no copy"),
        m => {
            let _ = write!(
                out,
                ", {m} cop{} ({})",
                if m == 1 { "y" } else { "ies" },
                lines(&copies)
            );
        }
    }
    out
}

/// What the code allocates, each kind with its lines.
fn allocations(made: &[(u32, Kind)]) -> String {
    let mut kinds: Vec<&Kind> = made.iter().map(|(_, k)| k).collect();
    kinds.sort_unstable();
    kinds.dedup();
    let each = |kind: &Kind| {
        let of = made.iter().filter(|(_, k)| k == kind);
        let at: Vec<u32> = of.map(|(l, _)| *l).collect();
        format!("{} ({})", kind.counted(at.len()), lines(&at))
    };
    if kinds.is_empty() {
        return "none".to_owned();
    }
    kinds.into_iter().map(each).collect::<Vec<_>>().join(", ")
}

/// The checks proved and dropped and those kept, each by kind and lines.
fn checks(proved: &[Check], kept: &[Check]) -> String {
    let mut parts = Vec::new();
    if !proved.is_empty() {
        parts.push(format!(
            "{} proved and dropped ({})",
            proved.len(),
            by_kind(proved)
        ));
    }
    if !kept.is_empty() {
        parts.push(format!("{} kept ({})", kept.len(), by_kind(kept)));
    }
    if parts.is_empty() {
        return "none".to_owned();
    }
    parts.join(", ")
}

/// Checks by kind, each kind in the order of its first line, as in `bounds, lines 9 and 10;
/// overflow, line 11`.
fn by_kind(checks: &[Check]) -> String {
    let mut kinds: Vec<&str> = Vec::new();
    for (kind, _) in checks {
        if !kinds.contains(kind) {
            kinds.push(kind);
        }
    }
    let each = |kind: &str| {
        let at: Vec<u32> = checks
            .iter()
            .filter(|(k, _)| *k == kind)
            .map(|(_, l)| *l)
            .collect();
        format!("{kind}, {}", lines(&at))
    };
    kinds.into_iter().map(each).collect::<Vec<_>>().join("; ")
}

/// Lines, each once and in order, as in `line 9`, `lines 9 and 10` or `lines 9, 10 and 12`.
fn lines(at: &[u32]) -> String {
    let mut at = at.to_vec();
    at.sort_unstable();
    at.dedup();
    let shown: Vec<String> = at.iter().map(u32::to_string).collect();
    match shown.as_slice() {
        [] => String::new(),
        [one] => format!("line {one}"),
        [init @ .., last] => format!("lines {} and {last}", init.join(", ")),
    }
}

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

/// The entries as JSON records, one per line.
pub(super) fn json(entries: &[Entry]) -> String {
    let mut out = String::new();
    for e in entries {
        let _ = writeln!(out, "{}", record(e));
    }
    out
}

fn record(e: &Entry) -> Value {
    let (reached, kept, lists) = match &e.compiled {
        Compiled::Unreached => (false, false, &[][..]),
        Compiled::Once => (true, false, &[][..]),
        Compiled::For(lists) => (true, false, lists.as_slice()),
        Compiled::Kept(lists) => (true, true, lists.as_slice()),
    };
    let instantiations: Vec<Value> = (lists.iter())
        .map(|args| {
            let pairs = args
                .iter()
                .map(|(n, t)| json!({ "parameter": n, "argument": t }));
            Value::Array(pairs.collect())
        })
        .collect();
    let mut by_line: Vec<(u32, usize, usize)> = Vec::new();
    for &(line, copy) in &e.costs.references {
        match by_line.last_mut() {
            Some((l, n, c)) if *l == line => (*n, *c) = (*n + 1, *c + usize::from(copy)),
            _ => by_line.push((line, 1, usize::from(copy))),
        }
    }
    let mut allocated: Vec<(u32, &Kind, usize)> = Vec::new();
    for (line, kind) in &e.costs.allocations {
        match allocated.last_mut() {
            Some((l, k, n)) if l == line && *k == kind => *n += 1,
            _ => allocated.push((*line, kind, 1)),
        }
    }
    let check = |cs: &[Check]| -> Vec<Value> {
        cs.iter()
            .map(|(kind, line)| json!({ "kind": kind, "line": line }))
            .collect()
    };
    json!({
        "at": e.at,
        "body": e.body,
        "file": e.file,
        "line": e.line,
        "header": e.header,
        "reached": reached,
        "dictionaries": kept,
        "instantiations": instantiations,
        "calls": e.dictionaries.iter().map(|(line, reason)| json!({ "line": line, "reason": reason })).collect::<Vec<_>>(),
        "references": by_line.iter().map(|(line, n, c)| json!({ "line": line, "operations": n, "copies": c })).collect::<Vec<_>>(),
        "allocations": allocated.into_iter().map(|(line, kind, n)| allocation(line, kind, n)).collect::<Vec<_>>(),
        "checks": { "proved": check(&e.costs.proved), "kept": check(&e.costs.kept) },
        "fused": e.fused.iter().map(|at| json!({ "loops": at.len(), "lines": at })).collect::<Vec<_>>(),
        "dropped": e.dropped.iter().map(crate::profile::Line::text).collect::<Vec<_>>(),
    })
}

/// `n` allocations of a kind at a line, a call of a native with the native it calls.
fn allocation(line: u32, kind: &Kind, n: usize) -> Value {
    let mut record = json!({ "line": line, "kind": kind.name(), "count": n });
    if let Kind::Native(f) = kind {
        record["of"] = json!(f);
    }
    record
}

#[cfg(test)]
mod tests {
    use super::{Kind, allocations};

    #[test]
    fn the_allocations_are_told_by_kind_with_their_lines() {
        let native = |name: &str| Kind::Native(name.to_owned());
        assert_eq!(allocations(&[]), "none");
        assert_eq!(
            allocations(&[
                (3, Kind::List),
                (4, Kind::Append),
                (4, Kind::Append),
                (5, native("Map.new")),
                (9, Kind::List),
                (9, native("List.sort")),
            ]),
            "2 lists (lines 3 and 9), 2 appends (line 4), 1 call of `List.sort` (line 9), \
             1 call of `Map.new` (line 5)"
        );
    }
}
