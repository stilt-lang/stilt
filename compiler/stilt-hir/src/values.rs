//! The values of value arguments (generics.value-arguments and generics.constant-arguments):
//! integer literals, and the constants of an integer type or `bool` that a type names, computed
//! while the program is checked.
//!
//! A constant's value is a constant expression (declarations.constant-expressions), so it is
//! computed from its syntax, through the scopes of the modules whose constants it names, and never
//! from their resolved bodies: the resolution of a module that names another's constant in a type
//! then depends only on that constant's text. The computation is no use of the constant's value, so
//! a run still evaluates it at its first use (declarations.constant-evaluation). Type checking
//! reads the values of the constants that an integer operator's operands name in the same way
//! (declarations.constant-arithmetic).

#![expect(
    clippy::drop_non_drop,
    reason = "salsa's macro drops each query's key, which an item's interned names leave with \
              nothing to free"
)]

mod arithmetic;
mod expanded;
mod find;
mod parts;

use stilt_db::{Db, Program};

use crate::hir::{BinaryOp, Item, Name, Value};

pub use arithmetic::{Fault, IntType, is_integer_operator};
pub use expanded::expanded_value;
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
    if IntType::of(&ty).is_none() && &*ty != "bool" {
        return other_type(db, program, &source);
    }
    let eval = Eval {
        db,
        program,
        source,
        expanded: false,
    };
    eval.computed(ty, &eval.source.declared.value)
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
/// (facts.known-signs): a constant of a module or of an inherent impl, written as an integer
/// literal, with or without a `-`, or by the integer operators from those and from other literal
/// constants.
// Salsa takes a query's key by value.
#[allow(clippy::needless_pass_by_value)]
#[salsa::tracked(cycle_result = no_literal)]
pub fn literal_value(db: &dyn Db, program: Program, constant: Constant) -> Option<i128> {
    let source = source(db, program, constant.clone())?;
    let eval = Eval {
        db,
        program,
        source,
        expanded: false,
    };
    if !eval.is_literal(&eval.source.declared.value, false) {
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

impl Computed {
    fn int(n: Result<i128, Fault>) -> Self {
        n.map_or(Self::Unknown, |n| Self::Value(Value::Int(n)))
    }
}

/// The computation of a constant's value, where it is declared.
struct Eval<'a> {
    db: &'a dyn Db,
    program: Program,
    source: Source,
    /// Whether macros' uses are expanded, in the constants that the value names too.
    expanded: bool,
}

impl Eval<'_> {
    /// What computing `part`, the value of a constant of the type named `ty`, gives.
    fn computed(&self, ty: Name, part: &Part) -> ConstValue {
        match self.value(ty, part, false) {
            Computed::Value(v) => ConstValue::Value(ty, v),
            Computed::Panics => ConstValue::Panics(ty),
            Computed::Written => ConstValue::Written(ty),
            Computed::Unknown => ConstValue::Unknown,
        }
    }

    /// The value of `part`, of the type named `ty`. `operand` tells whether it is in an operand
    /// of an integer operator, where whatever panics is an error
    /// (declarations.constant-arithmetic).
    fn value(&self, ty: Name, part: &Part, operand: bool) -> Computed {
        match (part, IntType::of(&ty)) {
            (Part::Int(n), Some(t)) if (t.range().0..=t.range().1).contains(n) => {
                Computed::Value(Value::Int(*n))
            }
            (Part::Bool(b), None) if &*ty == "bool" => Computed::Value(Value::Bool(*b)),
            (Part::Neg(x), Some(t)) => match self.value(ty, x, operand) {
                Computed::Value(Value::Int(n)) => match t.negated(n) {
                    Err(_) if !operand => Computed::Panics,
                    negated => Computed::int(negated),
                },
                other => other,
            },
            (Part::Not(x), Some(t)) => match self.value(ty, x, true) {
                Computed::Value(Value::Int(n)) => Computed::int(Ok(t.complement(n))),
                Computed::Written => Computed::Written,
                _ => Computed::Unknown,
            },
            (Part::Binary(op, operands), Some(t)) => {
                let (x, y) = &**operands;
                let amount = matches!(op, BinaryOp::Shl | BinaryOp::Shr);
                let by = if amount { self.own_type(y) } else { ty };
                match (self.value(ty, x, true), self.value(by, y, true)) {
                    (Computed::Value(Value::Int(left)), Computed::Value(Value::Int(right))) => t
                        .operate(*op, left, right)
                        .map_or(Computed::Unknown, Computed::int),
                    (Computed::Written, Computed::Value(_) | Computed::Written)
                    | (Computed::Value(_), Computed::Written) => Computed::Written,
                    _ => Computed::Unknown,
                }
            }
            (Part::Path(_) | Part::Constant(_), _) => {
                let Some(constant) = self.constant(part) else {
                    return Computed::Unknown;
                };
                let found = if self.expanded {
                    expanded_value(self.db, self.program, constant)
                } else {
                    const_value(self.db, self.program, constant)
                };
                match found {
                    ConstValue::Value(t, v) if *t == ty => Computed::Value(*v),
                    ConstValue::Panics(t) if *t == ty && !operand => Computed::Panics,
                    ConstValue::Written(t) if *t == ty => Computed::Written,
                    _ => Computed::Unknown,
                }
            }
            (Part::Macro, _) => Computed::Written,
            _ => Computed::Unknown,
        }
    }

    /// The integer type that a shift's amount has on its own (numbers.shift-amounts): that of
    /// the first constant it is computed from, or `i64` (numbers.literal-defaults).
    fn own_type(&self, amount: &Part) -> Name {
        self.written_type(amount)
            .unwrap_or_else(|| Name::from("i64"))
    }

    fn written_type(&self, part: &Part) -> Option<Name> {
        match part {
            Part::Path(_) | Part::Constant(_) => {
                let constant = self.constant(part)?;
                source(self.db, self.program, constant).map(|s| s.declared.ty)
            }
            Part::Neg(x) | Part::Not(x) => self.written_type(x),
            Part::Binary(BinaryOp::Shl | BinaryOp::Shr, operands) => self.written_type(&operands.0),
            Part::Binary(_, operands) => self
                .written_type(&operands.0)
                .or_else(|| self.written_type(&operands.1)),
            Part::Int(_) | Part::Bool(_) | Part::Macro | Part::Other => None,
        }
    }

    /// Whether `part` is written as a literal constant's value is. `operand` tells whether it is
    /// in an operand of an integer operator, where it may name another literal constant.
    fn is_literal(&self, part: &Part, operand: bool) -> bool {
        match part {
            Part::Int(_) => true,
            Part::Neg(x) => matches!(**x, Part::Int(_)) || operand && self.is_literal(x, true),
            Part::Not(x) => self.is_literal(x, true),
            Part::Binary(op, operands) => {
                is_integer_operator(*op)
                    && self.is_literal(&operands.0, true)
                    && self.is_literal(&operands.1, true)
            }
            Part::Path(path) if operand => self.named(path).is_some_and(|c| {
                !matches!(c, Constant::OfImpl { .. })
                    && literal_value(self.db, self.program, c).is_some()
            }),
            Part::Path(_) | Part::Constant(_) | Part::Bool(_) | Part::Macro | Part::Other => false,
        }
    }

    /// The constant that `part` names.
    fn constant(&self, part: &Part) -> Option<Constant> {
        match part {
            Part::Path(path) => self.named(path),
            Part::Constant(constant) => Some(constant.clone()),
            _ => None,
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
    IntType::of(ty).map(IntType::range)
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
