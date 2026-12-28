//! The text of a witness: the pattern of an arm that would match a value the others miss, as the
//! module of the `match` can write it (patterns.non-exhaustive-matches).

use stilt_hir::hir::{Item, Name};

use super::{Ctor, Pat};

/// A witness, as a program of `module` would write the pattern.
pub(super) fn show(p: &Pat, module: &str) -> String {
    match p {
        Pat::Wild => "_".to_owned(),
        Pat::Or(ps) => all(ps, module).join(" | "),
        Pat::Prefix(ps) => list(ps, true, module),
        Pat::Ctor(c, ps) => show_ctor(c, ps, module),
    }
}

/// The texts of several patterns.
fn all(ps: &[Pat], module: &str) -> Vec<String> {
    ps.iter().map(|p| show(p, module)).collect()
}

/// A witness built with a constructor, from the witnesses of its fields. An array's trailing `_`
/// are written `..`, as its patterns may write them (generics.array-patterns), so that a witness is
/// never as long as a large array.
fn show_ctor(c: &Ctor, ps: &[Pat], module: &str) -> String {
    match c {
        // The type of the value says which type's variant the name is
        // (patterns.variants-by-type).
        Ctor::Variant(v) if ps.is_empty() => v.name.to_string(),
        Ctor::Variant(v) => format!("{}({})", v.name, all(ps, module).join(", ")),
        Ctor::Bool(b) => b.to_string(),
        // A tuple of one element has a comma after it (declarations.tuples-and-unit).
        Ctor::Tuple(1) => format!("({},)", show(&ps[0], module)),
        Ctor::Tuple(_) => format!("({})", all(ps, module).join(", ")),
        Ctor::Record(item, fields) => record(item, fields, ps, module),
        Ctor::Int(_) | Ctor::Str(_) => "_".to_owned(),
        Ctor::Len(_) => list(ps, false, module),
        Ctor::Array(_) => {
            let kept = ps.len() - ps.iter().rev().take_while(|p| **p == Pat::Wild).count();
            list(&ps[..kept], kept < ps.len(), module)
        }
        Ctor::AtLeast(_) => list(ps, true, module),
    }
}

/// A record pattern. A declared record of `module` is written with its name. One of another
/// module, whose name the program may not be able to write, is written without it, as an
/// anonymous record is, and ends with `..`, as a pattern on a type parameter does
/// (records.anonymous-patterns).
fn record(item: &Item, fields: &[Name], ps: &[Pat], module: &str) -> String {
    let mut parts: Vec<String> = fields
        .iter()
        .zip(ps)
        .map(|(f, p)| format!("{f}: {}", show(p, module)))
        .collect();
    let named = *item.home == *module;
    if named && parts.is_empty() {
        return format!("{} {{}}", item.name);
    }
    if !named && !item.is_record() || parts.is_empty() {
        parts.push("..".to_owned());
    }
    let parts = parts.join(", ");
    if named {
        format!("{} {{ {parts} }}", item.name)
    } else {
        format!("{{ {parts} }}")
    }
}

/// A list pattern of these elements, followed by `..` if `open`.
fn list(ps: &[Pat], open: bool, module: &str) -> String {
    let mut parts = all(ps, module);
    if open {
        parts.push("..".to_owned());
    }
    format!("[{}]", parts.join(", "))
}
