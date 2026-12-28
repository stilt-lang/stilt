//! Mach-O's symbols (c.library-names): the table that `LC_SYMTAB` describes, of 64-bit
//! little-endian objects, as aarch64 macOS writes them.

use super::{Format, Held, Symbol, Table, appended, grown, put_u32, string, u32_at, u64_at};

const MAGIC: u32 = 0xfeed_facf;
const LC_SYMTAB: u32 = 0x2;
const N_STAB: u8 = 0xe0;
const N_TYPE: u8 = 0x0e;
const N_EXT: u8 = 0x01;
/// The size of an `nlist_64`.
const ENTRY: usize = 16;

/// Where `LC_SYMTAB` is, and the symbol and string tables it describes.
struct Symtab {
    command: usize,
    symbols: usize,
    count: usize,
    strings: usize,
    size: usize,
}

/// The object's `LC_SYMTAB`, none for one without, and no answer for no Mach-O object.
fn symtab(b: &[u8]) -> Option<Held<Symtab>> {
    if u32_at(b, 0)? != MAGIC {
        return None;
    }
    let mut at = 32;
    for _ in 0..u32_at(b, 16)? {
        let size = usize::try_from(u32_at(b, at + 4)?).ok()?;
        if u32_at(b, at)? == LC_SYMTAB {
            let field = |k: usize| u32_at(b, at + k).and_then(|v| usize::try_from(v).ok());
            return Some(Held::At(Symtab {
                command: at,
                symbols: field(8)?,
                count: field(12)?,
                strings: field(16)?,
                size: field(20)?,
            }));
        }
        if size == 0 {
            return None;
        }
        at += size;
    }
    Some(Held::Nothing)
}

/// The symbols of a Mach-O object. A debugging entry is no symbol a linker resolves, and a
/// common one, undefined with a size, is a definition.
pub(super) fn table(b: &[u8]) -> Option<Table> {
    let Held::At(st) = symtab(b)? else {
        return Some(Table {
            symbols: Vec::new(),
            format: Format::MachO,
        });
    };
    let strings = b.get(st.strings..st.strings + st.size)?;
    let mut symbols = Vec::with_capacity(st.count);
    for i in 0..st.count {
        let entry = st.symbols + ENTRY * i;
        let kind = *b.get(entry + 4)?;
        let external = kind & N_STAB == 0 && kind & N_EXT != 0;
        let defined = kind & N_TYPE != 0 || u64_at(b, entry + 8)? != 0;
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
        format: Format::MachO,
    })
}

/// The object with each symbol whose entry is at the first of a pair of `names` named the
/// second, its string table moved to its end.
pub(super) fn rewrite(b: &[u8], names: &[(usize, Vec<u8>)]) -> Option<Vec<u8>> {
    let Held::At(st) = symtab(b)? else {
        return None;
    };
    let (mut table, offsets) = grown(b.get(st.strings..st.strings + st.size)?, names);
    table.resize(table.len().next_multiple_of(8), 0);
    let (mut out, at) = appended(b, &table);
    put_u32(&mut out, st.command + 16, u32::try_from(at).ok()?);
    put_u32(&mut out, st.command + 20, u32::try_from(table.len()).ok()?);
    for ((entry, _), offset) in names.iter().zip(offsets) {
        put_u32(&mut out, *entry, offset);
    }
    Some(out)
}
