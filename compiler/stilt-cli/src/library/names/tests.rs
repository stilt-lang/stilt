//! Tests of the renaming of a library's names (c.library-names), on objects of both formats
//! that define an export, a function of their own and a common variable, and use a function of
//! the C library and one that another member defines.

use object::write::{Object, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, Object as _, ObjectSymbol, SymbolFlags, SymbolKind,
    SymbolScope,
};

use super::{Member, prefix, privatize};

/// An object that defines `defines`, each a function, and uses `uses`.
fn object(format: BinaryFormat, defines: &[&str], uses: &[&str]) -> Vec<u8> {
    let arch = match format {
        BinaryFormat::MachO => Architecture::Aarch64,
        _ => Architecture::X86_64,
    };
    let mut o = Object::new(format, arch, Endianness::Little);
    let text = o.section_id(object::write::StandardSection::Text);
    let code = o.append_section_data(text, &[0xc3; 16], 4);
    let symbol = |name: &str, section, value| Symbol {
        name: name.as_bytes().to_vec(),
        value,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section,
        flags: SymbolFlags::None,
    };
    for (i, name) in defines.iter().enumerate() {
        let at = code + 4 * i as u64;
        o.add_symbol(symbol(name, SymbolSection::Section(text), at));
    }
    for name in uses {
        o.add_symbol(symbol(name, SymbolSection::Undefined, 0));
    }
    o.write().expect("the object is written")
}

/// The external symbols of an object, defined or not, by name, sorted.
fn names(bytes: &[u8]) -> Vec<(String, bool)> {
    let file = object::File::parse(bytes).expect("the object reads");
    let mut found: Vec<(String, bool)> = (file.symbols())
        .filter(ObjectSymbol::is_global)
        .map(|s| (s.name().expect("a name").to_owned(), s.is_definition()))
        .collect();
    found.sort();
    found
}

fn renamed(format: BinaryFormat) -> (Vec<Member>, String) {
    let mut members = vec![
        Member {
            name: "main.o".to_owned(),
            bytes: object(
                format,
                &["area", "stilt_runtime_once"],
                &["helper", "malloc"],
            ),
        },
        Member {
            name: "runtime.o".to_owned(),
            bytes: object(format, &["helper"], &["malloc", "stilt_runtime_once"]),
        },
    ];
    let prefix = prefix("shapes", &[("main.o".to_owned(), members[0].bytes.clone())]);
    privatize(&mut members, &["area".to_owned()], &prefix).expect("the names are renamed");
    (members, prefix)
}

#[test]
fn an_elf_librarys_names_but_its_exports_and_the_c_librarys_take_its_prefix() {
    let (members, p) = renamed(BinaryFormat::Elf);
    let expected = [
        ("area".to_owned(), true),
        ("malloc".to_owned(), false),
        (format!("{p}helper"), false),
        (format!("{p}stilt_runtime_once"), true),
    ];
    assert_eq!(names(&members[0].bytes), expected);
    let expected = [
        ("malloc".to_owned(), false),
        (format!("{p}helper"), true),
        (format!("{p}stilt_runtime_once"), false),
    ];
    assert_eq!(names(&members[1].bytes), expected);
}

#[test]
fn a_mach_o_librarys_names_take_its_prefix_after_their_leading_underscore() {
    let (members, p) = renamed(BinaryFormat::MachO);
    let expected = [
        ("_area".to_owned(), true),
        ("_malloc".to_owned(), false),
        (format!("_{p}helper"), false),
        (format!("_{p}stilt_runtime_once"), true),
    ];
    assert_eq!(names(&members[0].bytes), expected);
    assert!(names(&members[1].bytes).contains(&(format!("_{p}helper"), true)));
}

#[test]
fn a_prefix_is_16_hexadecimal_digits_of_the_name_and_the_objects() {
    let one = prefix("one", &[("main.o".to_owned(), vec![1, 2])]);
    assert_eq!(one.len(), "stilt_".len() + 16 + 1);
    assert!(one.starts_with("stilt_") && one.ends_with('_'));
    assert_eq!(one, prefix("one", &[("main.o".to_owned(), vec![1, 2])]));
    assert_ne!(one, prefix("two", &[("main.o".to_owned(), vec![1, 2])]));
    assert_ne!(one, prefix("one", &[("main.o".to_owned(), vec![1, 3])]));
}
