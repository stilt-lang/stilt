//! The types of a function that a WebAssembly object defines (c.linked-functions), read from the
//! sections that the linker reads: the types, the imports and the functions of the module, and the
//! symbols of its `linking` section, which the tool conventions of WebAssembly describe.

use stilt_codegen_c::{Signature, WasmType};

/// The bytes that begin a module.
pub(super) const MAGIC: &[u8] = b"\0asm";

/// The flags of a symbol of the `linking` section: one that only its object sees, one that another
/// object defines, and an undefined one with a name of its own.
const LOCAL: u32 = 0x02;
const UNDEFINED: u32 = 0x10;
const NAMED: u32 = 0x40;

/// The subsection of the `linking` section that lists the symbols.
const SYMBOLS: u8 = 8;

/// Bytes read from their start. Each read gives `None` past their end.
#[derive(Clone, Copy)]
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn byte(&mut self) -> Option<u8> {
        let (&b, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(b)
    }

    /// An unsigned LEB128 number of 32 bits.
    fn number(&mut self) -> Option<u32> {
        let mut value = 0;
        for shift in (0..35).step_by(7) {
            let b = self.byte()?;
            value |= u32::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Some(value);
            }
        }
        None
    }

    /// The bytes that follow their length.
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = usize::try_from(self.number()?).ok()?;
        let (bytes, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(bytes)
    }

    /// Bounds of a memory or of a table: a flag for the second, then each.
    fn limits(&mut self) -> Option<()> {
        let flags = self.byte()?;
        self.number()?;
        if flags & 1 != 0 {
            self.number()?;
        }
        Some(())
    }
}

/// The types of the function `name`, if the object `module` defines it.
pub(super) fn function(module: &[u8], name: &str) -> Option<Signature> {
    let mut types = Vec::new();
    // The type of each function, those that the module imports first.
    let mut functions = Vec::new();
    let mut index = None;
    let mut rest = Reader(module.get(8..)?);
    while let Some(id) = rest.byte() {
        let mut section = Reader(rest.bytes()?);
        match id {
            0 if section.bytes()? == b"linking" => index = symbol(section, name),
            1 => types = signatures(section)?,
            2 => functions = imported(section)?,
            3 => {
                for _ in 0..section.number()? {
                    functions.push(section.number()?);
                }
            }
            _ => {}
        }
    }
    let ty = *functions.get(usize::try_from(index?).ok()?)?;
    types.get(usize::try_from(ty).ok()?)?.clone()
}

/// The types of the type section, `None` for one that no C function of the target has.
fn signatures(mut section: Reader<'_>) -> Option<Vec<Option<Signature>>> {
    let mut found = Vec::new();
    for _ in 0..section.number()? {
        // Each type is a function's, 0x60.
        if section.byte()? != 0x60 {
            return None;
        }
        let params: Option<Vec<WasmType>> = section.bytes()?.iter().map(|&b| value(b)).collect();
        let results: Option<Vec<WasmType>> = section.bytes()?.iter().map(|&b| value(b)).collect();
        found.push(params.zip(results).and_then(|(params, results)| {
            let result = results.first().copied();
            (results.len() < 2).then_some(Signature { params, result })
        }));
    }
    Some(found)
}

/// The type that a byte stands for.
fn value(b: u8) -> Option<WasmType> {
    match b {
        0x7f => Some(WasmType::I32),
        0x7e => Some(WasmType::I64),
        0x7d => Some(WasmType::F32),
        0x7c => Some(WasmType::F64),
        _ => None,
    }
}

/// The type of each function that the import section imports.
fn imported(mut section: Reader<'_>) -> Option<Vec<u32>> {
    let mut found = Vec::new();
    for _ in 0..section.number()? {
        section.bytes()?;
        section.bytes()?;
        match section.byte()? {
            0 => found.push(section.number()?),
            1 => {
                section.byte()?;
                section.limits()?;
            }
            2 => section.limits()?,
            // A global's type and whether it changes, or an exception's attribute and type.
            _ => {
                section.byte()?;
                section.number()?;
            }
        }
    }
    Some(found)
}

/// The index of the function whose symbol is `name`, of those that the `linking` section says the
/// object defines for others.
fn symbol(mut section: Reader<'_>, name: &str) -> Option<u32> {
    section.number()?;
    while let Some(id) = section.byte() {
        let mut symbols = Reader(section.bytes()?);
        if id != SYMBOLS {
            continue;
        }
        for _ in 0..symbols.number()? {
            let kind = symbols.byte()?;
            let flags = symbols.number()?;
            let defined = flags & UNDEFINED == 0;
            match kind {
                // Data: its name, then its segment, its offset and its size.
                1 => {
                    symbols.bytes()?;
                    if defined {
                        for _ in 0..3 {
                            symbols.number()?;
                        }
                    }
                }
                // A section, by its index.
                3 => {
                    symbols.number()?;
                }
                // A function, a global, an exception or a table: its index, then its name, which
                // an undefined one takes from its import.
                _ => {
                    let index = symbols.number()?;
                    let named = defined || flags & NAMED != 0;
                    let own = if named { symbols.bytes()? } else { &[] };
                    if kind == 0 && defined && flags & LOCAL == 0 && own == name.as_bytes() {
                        return Some(index);
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::function;

    /// A section: its number, its length and its bytes.
    fn section(id: u8, bytes: &[u8]) -> Vec<u8> {
        let mut out = vec![id, u8::try_from(bytes.len()).unwrap()];
        out.extend_from_slice(bytes);
        out
    }

    /// An object that imports `env.far`, a function `(i64) -> ()`, and defines `near`, a function
    /// `(i32, f64) -> i32`, a function `own` that only it sees, and the variable `data`.
    fn object() -> Vec<u8> {
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        out.extend(section(1, b"\x02\x60\x01\x7e\x00\x60\x02\x7f\x7c\x01\x7f"));
        out.extend(section(
            2,
            b"\x02\x03env\x06memory\x02\x00\x00\x03env\x03far\x00\x00",
        ));
        out.extend(section(3, b"\x02\x01\x01"));
        let mut linking = b"\x07linking\x02".to_vec();
        let mut symbols = vec![4];
        symbols.extend_from_slice(b"\x00\x10\x00");
        symbols.extend_from_slice(b"\x01\x00\x04data\x00\x00\x04");
        symbols.extend_from_slice(b"\x00\x02\x01\x03own");
        symbols.extend_from_slice(b"\x00\x00\x02\x04near");
        linking.extend(section(8, &symbols));
        out.extend(section(0, &linking));
        out
    }

    #[test]
    fn a_function_that_an_object_defines_has_its_types() {
        let near = function(&object(), "near").expect("near is defined");
        assert_eq!(near.to_string(), "(i32, f64) -> i32");
    }

    #[test]
    fn what_an_object_imports_keeps_or_holds_as_data_is_no_function_of_its() {
        for name in ["far", "own", "data", "absent"] {
            assert_eq!(function(&object(), name), None, "{name}");
        }
    }

    #[test]
    fn an_object_cut_short_defines_nothing() {
        let object = object();
        for end in 0..object.len() {
            assert_eq!(function(&object[..end], "near"), None, "{end}");
        }
    }
}
