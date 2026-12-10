//! ELF's symbols (c.library-names): the table of the section of type `SHT_SYMTAB` and the string
//! table it links, of 64-bit little-endian relocatable objects, as x86-64 and aarch64 Linux
//! write them.

use super::{
    Format, Held, Symbol, Table, appended, grown, put_u64, string, u16_at, u32_at, u64_at,
};

const SHT_SYMTAB: u32 = 2;
const STT_SECTION: u8 = 3;
const STT_FILE: u8 = 4;
/// The size of an `Elf64_Sym`.
const ENTRY: usize = 24;

/// The section headers of an ELF object: where the first is, and the size and number of them.
fn headers(b: &[u8]) -> Option<(usize, usize, usize)> {
    if b.get(..6)? != b"\x7fELF\x02\x01" {
        return None;
    }
    let first = usize::try_from(u64_at(b, 0x28)?).ok()?;
    let size = usize::from(u16_at(b, 0x3a)?);
    let count = match u16_at(b, 0x3c)? {
        // Past 65,279 sections, the first header's size holds their number.
        0 if first != 0 => usize::try_from(u64_at(b, first + 32)?).ok()?,
        n => usize::from(n),
    };
    Some((first, size, count))
}

/// The header of the symbol table and that of the string table it links, if it has one.
fn tables(b: &[u8]) -> Option<Held<(usize, usize)>> {
    let (first, size, count) = headers(b)?;
    for i in 0..count {
        let header = first + i * size;
        if u32_at(b, header + 4)? == SHT_SYMTAB {
            let link = usize::try_from(u32_at(b, header + 40)?).ok()?;
            return Some(Held::At((header, first + link * size)));
        }
    }
    Some(Held::Nothing)
}

/// A section's offset and size, from its header.
fn extent(b: &[u8], header: usize) -> Option<(usize, usize)> {
    let offset = usize::try_from(u64_at(b, header + 24)?).ok()?;
    Some((offset, usize::try_from(u64_at(b, header + 32)?).ok()?))
}

/// The symbols of an ELF object. A symbol of a section or a file names no code.
pub(super) fn table(b: &[u8]) -> Option<Table> {
    let Held::At((symtab, strtab)) = tables(b)? else {
        return Some(Table {
            symbols: Vec::new(),
            format: Format::Elf,
        });
    };
    let (at, size) = extent(b, symtab)?;
    let (s_at, s_size) = extent(b, strtab)?;
    let strings = b.get(s_at..s_at + s_size)?;
    let mut symbols = Vec::with_capacity(size / ENTRY);
    for i in 0..size / ENTRY {
        let entry = at + ENTRY * i;
        let info = *b.get(entry + 4)?;
        let kind = info & 0xf;
        let external = info >> 4 != 0 && kind != STT_SECTION && kind != STT_FILE;
        let defined = u16_at(b, entry + 6)? != 0;
        let name = string(strings, usize::try_from(u32_at(b, entry)?).ok()?);
        symbols.push(Symbol {
            name,
            entry,
            external,
            defined,
        });
    }
    Some(Table {
        symbols,
        format: Format::Elf,
    })
}

/// The object with each symbol whose entry is at the first of a pair of `names` named the
/// second, its string table moved to its end. Section names that the table also holds keep
/// their offsets, since the new table starts with the old one.
pub(super) fn rewrite(b: &[u8], names: &[(usize, Vec<u8>)]) -> Option<Vec<u8>> {
    let Held::At((_, strtab)) = tables(b)? else {
        return None;
    };
    let (s_at, s_size) = extent(b, strtab)?;
    let (table, offsets) = grown(b.get(s_at..s_at + s_size)?, names);
    let (mut out, at) = appended(b, &table);
    put_u64(&mut out, strtab + 24, u64::try_from(at).ok()?);
    put_u64(&mut out, strtab + 32, u64::try_from(table.len()).ok()?);
    for ((entry, _), offset) in names.iter().zip(offsets) {
        super::put_u32(&mut out, *entry, offset);
    }
    Some(out)
}
