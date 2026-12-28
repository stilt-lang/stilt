//! The values of value arguments (generics.value-arguments and generics.constant-arguments):
//! integer literals, and the constants of an integer type or `bool` that a type names, computed
//! while the program is checked.
//!
//! A constant's value is a constant expression (declarations.constant-expressions), so it is
//! computed from its syntax, through the scopes of the modules whose constants it names, and never
//! from their resolved bodies: the resolution of a module that names another's constant in a type
//! then depends only on that constant's text. The computation is no use of the constant's value, so
//! a run still evaluates it at its first use (declarations.constant-evaluation).

#![expect(
    clippy::drop_non_drop,
    reason = "salsa's macro drops each query's key, which an item's interned names leave with \
              nothing to free"
)]

mod find;
mod parts;

use stilt_db::{Db, Program};

use crate::hir::{Item, Name, Value};

pub use find::{Named, member_constant};
use find::{Source, named, names_type, source};
use parts::Part;

/// A constant, by where its value is written.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Constant {
    /// One of a module.
    Global(Item),
    /// One of an inherent impl of a type.
    Member(Item, Name),
    /// One that a type has through a trait it implements, with the impl's value or the trait's
    /// default (traits.trait-constants).
    OfImpl {
        /// The trait.
        of: Item,
        /// The type.
        owner: Item,
        /// The constant's name.
        name: Name,
    },
}

impl Constant {
    /// The constant `item` of a module, or the constant `member` of the inherent impls of the type
    /// `item`.
    #[must_use]
    pub fn of(item: Item, member: Option<Name>) -> Self {
        match member {
            Some(name) => Self::Member(item, name),
            None => Self::Global(item),
        }
    }
}

/// What computing a constant gives, as a value argument reads it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstValue {
    /// The value of a constant of the primitive type named first.
    Value(Name, Value),
    /// A constant of the primitive type named first whose first use panics, where a unary `-`
    /// overflows (declarations.constant-evaluation).
    Panics(Name),
    /// A constant of the primitive type named first whose value a macro's use writes, in whole or
    /// in part (generics.constant-arguments).
    Written(Name),
    /// A constant of a type that no value parameter has, with what its value is, as "a `List`".
    OtherType(String),
    /// A constant with an error of its own, which is reported where it is declared.
    Unknown,
}

/// The value of a constant.
// Salsa takes a query's key by value.
#[allow(clippy::needless_pass_by_value)]
#[salsa::tracked(cycle_result = no_value)]
pub fn const_value(db: &dyn Db, program: Program, constant: Constant) -> ConstValue {
    let Some(source) = source(db, program, constant) else {
        return ConstValue::Unknown;
    };
    let ty = source.declared.ty;
    if int_range(&ty).is_none() && &*ty != "bool" {
        return other_type(db, program, &source);
    }
    let eval = Eval {
        db,
        program,
        source,
    };
    match eval.value(ty, &eval.source.declared.value) {
        Computed::Value(v) => ConstValue::Value(ty, v),
        Computed::Panics => ConstValue::Panics(ty),
        Computed::Written => ConstValue::Written(ty),
        Computed::Unknown => ConstValue::Unknown,
    }
}

/// A constant whose type isn't one of a value parameter, or one whose type has an error.
fn other_type(db: &dyn Db, program: Program, source: &Source) -> ConstValue {
    let Source { declared, home, .. } = source;
    let path = &declared.named;
    if !declared.complete || !path.is_empty() && !names_type(db, program, *home, path) {
        return ConstValue::Unknown;
    }
    let shown = path.iter().map(|n| &**n).collect::<Vec<_>>().join(".");
    ConstValue::OtherType(if shown.is_empty() {
        "a tuple, a record or a function".to_owned()
    } else {
        format!("a `{shown}`")
    })
}

/// Constants in a cycle have no value: the cycle is an error of its own
/// (declarations.constant-cycles).
fn no_value(_: &dyn Db, _: salsa::Id, _: Program, _: Constant) -> ConstValue {
    ConstValue::Unknown
}

/// The value of a literal constant, the number it stands for wherever it is named
/// (facts.known-signs): a constant written as an integer literal, with or without a `-` directly
/// before it.
// Salsa takes a query's key by value.
#[allow(clippy::needless_pass_by_value)]
#[salsa::tracked(cycle_result = no_literal)]
pub fn literal_value(db: &dyn Db, program: Program, constant: Constant) -> Option<i128> {
    let source = source(db, program, constant.clone())?;
    if !matches!(source.declared.value, Part::Int(_)) {
        return None;
    }
    match const_value(db, program, constant) {
        ConstValue::Value(_, Value::Int(n)) => Some(*n),
        _ => None,
    }
}

fn no_literal(_: &dyn Db, _: salsa::Id, _: Program, _: Constant) -> Option<i128> {
    None
}

/// What a part of a constant's value computes to.
enum Computed {
    Value(Value),
    /// A panic at the constant's first use.
    Panics,
    /// Nothing before a macro's use is expanded.
    Written,
    /// Nothing: an error, which the constant's declaration reports.
    Unknown,
}

/// The computation of a constant's value, where it is declared.
struct Eval<'a> {
    db: &'a dyn Db,
    program: Program,
    source: Source,
}

impl Eval<'_> {
    /// The value of `part`, of the type named `ty`.
    fn value(&self, ty: Name, part: &Part) -> Computed {
        match (part, int_range(&ty)) {
            (Part::Int(n), Some((low, high))) if low <= *n && *n <= high => {
                Computed::Value(Value::Int(*n))
            }
            (Part::Bool(b), None) if &*ty == "bool" => Computed::Value(Value::Bool(*b)),
            (Part::Neg(x), Some((low, high))) => match self.value(ty, x) {
                Computed::Value(Value::Int(n)) if low <= -n && -n <= high => {
                    Computed::Value(Value::Int(-n))
                }
                Computed::Value(_) => Computed::Panics,
                other => other,
            },
            (Part::Path(path), _) => {
                let Some(constant) = self.named(path) else {
                    return Computed::Unknown;
                };
                match const_value(self.db, self.program, constant) {
                    ConstValue::Value(t, v) if *t == ty => Computed::Value(*v),
                    ConstValue::Panics(t) if *t == ty => Computed::Panics,
                    ConstValue::Written(t) if *t == ty => Computed::Written,
                    _ => Computed::Unknown,
                }
            }
            (Part::Macro, _) => Computed::Written,
            _ => Computed::Unknown,
        }
    }

    fn named(&self, path: &[Name]) -> Option<Constant> {
        let Source { home, owner, .. } = &self.source;
        named(self.db, self.program, (*home, owner.as_ref()), path)
    }
}

/// The integer types' ranges, by their names.
#[must_use]
pub fn int_range(ty: &str) -> Option<(i128, i128)> {
    let bits = match ty {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i64" | "u64" => 64,
        _ => return None,
    };
    Some(if ty.starts_with('u') {
        (0, (1i128 << bits) - 1)
    } else {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    })
}

/// The value of an integer literal's text, `_` separators removed, negated if `negative`, or
/// `None` when it is beyond every integer type's range.
#[must_use]
pub fn int_literal(text: &str, negative: bool) -> Option<i128> {
    let lower = text.to_ascii_lowercase();
    let (radix, digits) = match lower.get(..2) {
        Some("0x") => (16, &lower[2..]),
        Some("0o") => (8, &lower[2..]),
        Some("0b") => (2, &lower[2..]),
        _ => (10, &lower[..]),
    };
    let magnitude = u128::from_str_radix(digits, radix).ok()?;
    let n = i128::try_from(magnitude).ok()?;
    Some(if negative { -n } else { n })
}
