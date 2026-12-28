//! The names a library defines (c.library-names): every name that one of its members defines,
//! the runtime's included, but its exported functions', is renamed with a prefix of the
//! library's own, after the platform's leading `_` where it has one, in every member that
//! defines or uses it. A name that no member defines, as the C library's, keeps its own. So two
//! libraries never define one name, and a C program links any number of them.
//!
//! A relocation names a symbol by its index, never by its name, so renaming rewrites the
//! string table alone: the new table, the old one followed by the new names, goes at the end of
//! the object, and the symbol table's entries point into it.

mod elf;
mod macho;

use std::collections::BTreeSet;
use std::fmt::Write;

use super::archive::Member;

/// A symbol of an object's table: its name, where the table holds the offset of its name, and
/// whether it is external, and defined there.
pub(super) struct Symbol {
    pub(super) name: Vec<u8>,
    pub(super) entry: usize,
    pub(super) external: bool,
    pub(super) defined: bool,
}

/// An object's symbols, and where its string table is described.
pub(super) struct Table {
    pub(super) symbols: Vec<Symbol>,
    pub(super) format: Format,
}

/// The formats of the targets that build libraries.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Format {
    /// ELF, whose names have no leading `_`.
    Elf,
    /// Mach-O, whose C names start with `_`.
    MachO,
}

/// The prefix of a library's names: `stilt_`, 16 hexadecimal digits of a hash of its name
/// and of its program's objects, and `_`.
pub(crate) fn prefix(name: &str, objects: &[(String, Vec<u8>)]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(name.as_bytes());
    for (member, bytes) in objects {
        hasher.update(&[0]);
        hasher.update(member.as_bytes());
        hasher.update(&[0]);
        hasher.update(bytes);
    }
    let digits = (hasher.finalize().as_bytes()[..8].iter()).fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    });
    format!("stilt_{digits}_")
}

/// Renames every name that `members` define but the exported functions `exports`, with
/// `prefix`. A member that isn't an object of the target's format is refused.
pub(crate) fn privatize(
    members: &mut [Member],
    exports: &[String],
    prefix: &str,
) -> Result<(), String> {
    let tables: Vec<Table> = (members.iter())
        .map(|m| table(&m.bytes).ok_or_else(|| format!("{} is no object", m.name)))
        .collect::<Result<_, _>>()?;
    let Some(format) = tables.first().map(|t| t.format) else {
        return Ok(());
    };
    let kept: BTreeSet<Vec<u8>> = exports.iter().map(|e| symbol(format, e)).collect();
    let defined: BTreeSet<&[u8]> = (tables.iter())
        .flat_map(|t| t.symbols.iter())
        .filter(|s| s.external && s.defined && !s.name.is_empty())
        .map(|s| s.name.as_slice())
        .filter(|n| !kept.contains(*n))
        .collect();
    let renamed = |name: &[u8]| defined.contains(name).then(|| rename(format, prefix, name));
    for (member, t) in members.iter_mut().zip(&tables) {
        let names: Vec<(usize, Vec<u8>)> = (t.symbols.iter())
            .filter(|s| s.external)
            .filter_map(|s| renamed(&s.name).map(|n| (s.entry, n)))
            .collect();
        if names.is_empty() {
            continue;
        }
        member.bytes = match t.format {
            Format::Elf => elf::rewrite(&member.bytes, &names),
            Format::MachO => macho::rewrite(&member.bytes, &names),
        }
        .ok_or_else(|| format!("{} has a string table that can't be rewritten", member.name))?;
    }
    Ok(())
}

/// The symbols of an object, if it is one of a format that builds libraries.
pub(super) fn table(bytes: &[u8]) -> Option<Table> {
    elf::table(bytes).or_else(|| macho::table(bytes))
}

/// What an object of a format holds of its symbol table: none, or the one found at `T`.
pub(super) enum Held<T> {
    Nothing,
    At(T),
}

/// The symbol of the C name `name` in `format`.
fn symbol(format: Format, name: &str) -> Vec<u8> {
    match format {
        Format::Elf => name.as_bytes().to_vec(),
        Format::MachO => [b"_", name.as_bytes()].concat(),
    }
}

/// `name` with `prefix`, after the leading `_` of a Mach-O name.
fn rename(format: Format, prefix: &str, name: &[u8]) -> Vec<u8> {
    match (format, name.split_first()) {
        (Format::MachO, Some((b'_', rest))) => [b"_", prefix.as_bytes(), rest].concat(),
        _ => [prefix.as_bytes(), name].concat(),
    }
}

/// `old`, the bytes of a string table, followed by each name of `names` and a NUL: the new
/// table, and the offset of each new name in it.
pub(super) fn grown(old: &[u8], names: &[(usize, Vec<u8>)]) -> (Vec<u8>, Vec<u32>) {
    let mut table = old.to_vec();
    let mut offsets = Vec::with_capacity(names.len());
    for (_, name) in names {
        offsets.push(u32::try_from(table.len()).unwrap_or(u32::MAX));
        table.extend_from_slice(name);
        table.push(0);
    }
    (table, offsets)
}

/// `bytes`, padded with zeros to a multiple of 8, then `tail`: the new end of an object, and
/// where `tail` starts.
pub(super) fn appended(bytes: &[u8], tail: &[u8]) -> (Vec<u8>, usize) {
    let mut out = bytes.to_vec();
    out.resize(bytes.len().next_multiple_of(8), 0);
    let at = out.len();
    out.extend_from_slice(tail);
    (out, at)
}

/// The little-endian `u16`, `u32` and `u64` at `at`, and writing a `u32` or a `u64` there.
pub(super) fn u16_at(b: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(at..at + 2)?.try_into().ok()?))
}

pub(super) fn u32_at(b: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?))
}

pub(super) fn u64_at(b: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?))
}

pub(super) fn put_u32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

pub(super) fn put_u64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// The bytes of the NUL-ended string at `at` of `table`.
pub(super) fn string(table: &[u8], at: usize) -> Vec<u8> {
    let rest = table.get(at..).unwrap_or_default();
    let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    rest[..end].to_vec()
}

#[cfg(test)]
mod tests;
