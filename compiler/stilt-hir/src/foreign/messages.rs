//! What a message says of a type that C doesn't hold (c.types-c-takes and c.element-types), in a
//! signature and at a call alike.

use super::layout::{Refusal, refusal};
use crate::decls::Lookup;
use crate::hir::Ty;

/// What to do about a field that C can't hold.
const FIELD_HELP: &str = "C holds numbers, `bool`, `c.Ptr`, `c.Str`, arrays and records of these. \
     For a `char *` member write `c.Str`, and for a `char name[32]` member write \
     `array.Array<u8, 32>`.";

/// What to do about a handle type where C must hold a value.
const HANDLE_HELP: &str = "A record with no fields stands for a struct that C doesn't show. Pass \
     its address to the C library's functions, or declare the fields that the header gives.";

/// What to do about any other type.
const WHOLE_HELP: &str = "Lend a list's elements with `with_ptr` and a string with `with_c_str`, \
     and declare a struct as a record of what C holds.";

/// Why C holds no value of `t`, a type that [`super::layout()`] gives `None` for, and what to do
/// about it.
#[must_use]
pub fn unheld(decls: &dyn Lookup, t: &Ty) -> (String, &'static str) {
    match refusal(decls, t) {
        Refusal::Field(record, field, ty) => (
            format!(
                "C can't hold a `{}`, because its field `{field}` is {}",
                record.name,
                a(&shown(&ty))
            ),
            FIELD_HELP,
        ),
        Refusal::Handle(record) => (
            format!(
                "`{}` has no fields, so nothing can be read or written at its address",
                record.name
            ),
            HANDLE_HELP,
        ),
        Refusal::Whole => (
            format!(
                "C can't hold a `{}`: use a number, `bool`, a `c.Ptr`, a `c.Str` or a record of \
                 these",
                shown(t)
            ),
            WHOLE_HELP,
        ),
    }
}

/// A type in backquotes, after the article that its first letter takes.
pub(super) fn a(shown: &str) -> String {
    let vowel = shown.starts_with(['a', 'e', 'i', 'o', 'A', 'E', 'I', 'O']);
    format!("{} `{shown}`", if vowel { "an" } else { "a" })
}

/// A type as a program writes it, but for the parts of a function type, which C never holds.
pub(super) fn shown(t: &Ty) -> String {
    let list = |ts: &[Ty]| ts.iter().map(shown).collect::<Vec<_>>().join(", ");
    match t {
        Ty::Con(item, args) if args.is_empty() => item.name.to_string(),
        Ty::Con(item, args) if item.is_record() => {
            let fields: Vec<String> = (item.record_fields().iter().zip(args))
                .map(|(f, t)| format!("{f}: {}", shown(t)))
                .collect();
            format!("{{ {} }}", fields.join(", "))
        }
        Ty::Con(item, args) => format!("{}<{}>", item.name, list(args)),
        Ty::Tuple(ts) => format!("({})", list(ts)),
        Ty::Value(v) => v.to_string(),
        Ty::Fn(_) => "fn".to_owned(),
        Ty::Handler(_) => "handler".to_owned(),
        Ty::App(..) | Ty::Param(_) | Ty::SelfTy | Ty::Spread(..) | Ty::Error => "_".to_owned(),
    }
}
