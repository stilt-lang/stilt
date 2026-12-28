//! Whether an archive of a target's toolchain defines a C function, and for WebAssembly, with which
//! types (c.linked-functions).
//!
//! An archive begins with a table of the symbols that its members define, which gives the member
//! that the linker takes for each. That member then says whether the symbol is a function's: a
//! variable, such as `environ`, is none.

use std::collections::HashMap;

use object::read::archive::{ArchiveFile, ArchiveOffset};
use object::{Object, ObjectSymbol, SymbolKind};
use stilt_codegen_c::Signature;

/// A C function that a library defines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Defined {
    /// In a native library, which doesn't say its types.
    Native,
    /// In a WebAssembly library, with its types.
    WebAssembly(Signature),
}

/// An archive.
#[derive(Debug)]
struct Archive<'a> {
    file: ArchiveFile<'a>,
    bytes: &'a [u8],
    /// The place of the member that defines each symbol.
    members: HashMap<&'a [u8], ArchiveOffset>,
}

/// The archives and the objects that an executable links, in the order in which the linker reads
/// them.
#[derive(Debug, Default)]
pub(super) struct Libraries<'a> {
    archives: Vec<Archive<'a>>,
    objects: Vec<&'a [u8]>,
}

impl<'a> Libraries<'a> {
    /// Adds a file: an archive, or an object.
    pub(super) fn add(&mut self, bytes: &'a [u8]) -> Result<(), object::Error> {
        if !bytes.starts_with(&object::archive::MAGIC) {
            self.objects.push(bytes);
            return Ok(());
        }
        let file = ArchiveFile::parse(bytes)?;
        let mut members = HashMap::new();
        for symbol in file.symbols()?.into_iter().flatten() {
            let symbol = symbol?;
            members.entry(symbol.name()).or_insert(symbol.offset());
        }
        self.archives.push(Archive {
            file,
            bytes,
            members,
        });
        Ok(())
    }

    /// The function `name`, if one of the files defines it.
    pub(super) fn function(&self, name: &str) -> Result<Option<Defined>, object::Error> {
        if let Some(found) = self.objects.iter().find_map(|o| function_of(o, name)) {
            return Ok(Some(found));
        }
        for archive in &self.archives {
            if let Some(&offset) = archive.members.get(name.as_bytes()) {
                let member = archive.file.member(offset)?;
                return Ok(function_of(member.data(archive.bytes)?, name));
            }
        }
        Ok(None)
    }
}

/// The function `name`, if the object `bytes` defines it.
fn function_of(bytes: &[u8], name: &str) -> Option<Defined> {
    if bytes.starts_with(super::wasm::MAGIC) {
        return super::wasm::function(bytes, name).map(Defined::WebAssembly);
    }
    let file = object::File::parse(bytes).ok()?;
    file.symbols()
        .find(|s| s.is_definition() && !s.is_local() && s.name() == Ok(name))
        .map(|s| s.kind())
        .filter(|kind| !matches!(kind, SymbolKind::Data | SymbolKind::Tls))
        .map(|_| Defined::Native)
}
