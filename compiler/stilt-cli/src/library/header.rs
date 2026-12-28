//! A library's header (c.library-header): C11 and C++ alike, it declares each exported function in
//! the order of c.library-header, after the first paragraph of its doc comment, each parameter with
//! its name, but for a name that C or C++ code can already mean, as an exported function's own
//! can't be (c.exported-names), which would break the declaration: such a parameter is written by
//! its type alone.

use std::fmt::Write as _;

use stilt_mir::Export;

use super::names::digits;

/// The guard of the library `name`'s header, which is no other name's, so that a C file can
/// include the headers of `my-lib` and of `my_lib`, and no header's of the C library.
fn guard(name: &str) -> String {
    let mut guard: String = name
        .bytes()
        .map(|b| {
            if b.is_ascii_alphanumeric() {
                char::from(b.to_ascii_uppercase())
            } else {
                '_'
            }
        })
        .collect();
    // A C name starts with no digit.
    if guard.starts_with(|c: char| c.is_ascii_digit()) {
        guard.insert(0, '_');
    }
    // A name that isn't its guard in small letters shares the guard's letters with another name,
    // and C keeps the guards that start with a `_` for itself, as `_STDINT_H`.
    if guard.to_ascii_lowercase() != name || guard.starts_with('_') {
        let _ = write!(guard, "_{}", digits(&blake3::hash(name.as_bytes())));
    }
    guard + "_H"
}

/// The header of the library `name` that exports `exports`.
pub(crate) fn header(name: &str, exports: &[Export]) -> String {
    let guard = guard(name);
    let mut out = format!(
        "#ifndef {guard}\n#define {guard}\n\n#include <stdbool.h>\n#include <stdint.h>\n\n\
         #ifdef __cplusplus\nextern \"C\" {{\n#endif\n\n"
    );
    for export in exports {
        for line in &export.doc {
            // A comment line that ends in a backslash would continue onto the declaration.
            let line = line.trim_end().trim_end_matches('\\').trim_end();
            if line.is_empty() {
                out.push_str("//\n");
            } else {
                let _ = writeln!(out, "// {line}");
            }
        }
        let _ = writeln!(out, "{};\n", declaration(export));
    }
    out.push_str("#ifdef __cplusplus\n}\n#endif\n\n#endif\n");
    out
}

/// An exported function's declaration: its result, its name, and each parameter's type, with
/// its name where C can take it.
fn declaration(export: &Export) -> String {
    let result = export.result.map_or("void", |t| t.c_name());
    let params: Vec<String> = export
        .params
        .iter()
        .enumerate()
        .map(|(i, t)| match export.names.get(i) {
            Some(name) if !name.is_empty() && !stilt_hir::exports::taken(name) => {
                format!("{} {name}", t.c_name())
            }
            _ => t.c_name().to_owned(),
        })
        .collect();
    let params = if params.is_empty() {
        "void".to_owned()
    } else {
        params.join(", ")
    };
    format!("{result} {}({params})", export.symbol)
}

#[cfg(test)]
mod tests {
    use super::{guard, header};

    #[test]
    fn a_guard_is_the_name_in_capitals() {
        // c.library-header.
        assert_eq!(guard("my_lib2"), "MY_LIB2_H");
        assert!(header("my_lib2", &[]).starts_with("#ifndef MY_LIB2_H\n#define MY_LIB2_H\n"));
    }

    #[test]
    fn names_with_other_bytes_have_guards_of_their_own() {
        // c.library-header: other bytes are written `_`, a `_` comes before a digit, and a hash of
        // the name follows what another name could give too.
        for (name, start) in [
            ("my-lib", "MY_LIB_"),
            ("My_lib", "MY_LIB_"),
            ("9lib", "_9LIB_"),
            ("_stdint", "_STDINT_"),
        ] {
            let guard = guard(name);
            let hash = guard
                .strip_prefix(start)
                .and_then(|rest| rest.strip_suffix("_H"))
                .unwrap_or_else(|| panic!("{guard} for {name}"));
            assert_eq!(hash, &blake3::hash(name.as_bytes()).to_hex()[..16]);
        }
    }
}
