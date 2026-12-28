//! C's types as a declaration of Stilt gives them (c.header-declarations), read from the trees
//! that clang prints of them.

use std::collections::HashMap;

use super::decls::Declarations;
use super::tree::Node;

/// A type of C, as far as a declaration can give it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Type {
    Void,
    Bool,
    /// An integer of so many bytes, and whether it has a sign.
    Integer(u64, bool),
    /// A floating-point number of 4 or 8 bytes.
    Float(u64),
    /// `const char *`.
    Text,
    /// An address of another, and whether C declares what is there `const`.
    Address(Box<Type>, bool),
    /// The address of a function.
    Function,
    /// An array of so many elements, 0 when C doesn't say.
    Array(Box<Type>, u64),
    /// A struct or a union, by its place in [`Declarations::records`].
    Record(usize),
    /// A type that no declaration gives, as C writes it.
    Other(String),
}

/// What tells C's types apart on a target.
#[derive(Debug)]
pub(super) struct Types<'a> {
    pub(super) declarations: &'a Declarations,
    /// The numbers, by the names that clang gives them.
    pub(super) numbers: HashMap<&'static str, Type>,
    /// The integer that holds each enumeration of [`Declarations::enumerations`].
    pub(super) enumerations: HashMap<usize, Type>,
}

/// The types of numbers whose width or sign C leaves to the target, or that Stilt has.
pub(super) const NUMBERS: [&str; 14] = [
    "char",
    "signed char",
    "unsigned char",
    "short",
    "unsigned short",
    "int",
    "unsigned int",
    "long",
    "unsigned long",
    "long long",
    "unsigned long long",
    "float",
    "double",
    "long double",
];

impl Types<'_> {
    /// The type that `node` is.
    pub(super) fn read(&self, node: &Node) -> Type {
        let Some((core, _)) = peeled(node) else {
            return Type::Other("va_list".to_owned());
        };
        let other = || Type::Other(core.ty.qual_type.clone());
        let element = || core.inner.first().map_or_else(other, |n| self.read(n));
        match core.kind.as_str() {
            "BuiltinType" => match core.ty.qual_type.as_str() {
                "void" => Type::Void,
                "_Bool" | "bool" => Type::Bool,
                name => self.numbers.get(name).cloned().unwrap_or_else(other),
            },
            "PointerType" => {
                let to = core.inner.first();
                to.and_then(|to| self.address(to)).unwrap_or_else(other)
            }
            "ConstantArrayType" => Type::Array(Box::new(element()), core.size),
            "IncompleteArrayType" => Type::Array(Box::new(element()), 0),
            "RecordType" => (self.declarations.record_of(core)).map_or_else(other, Type::Record),
            "EnumType" => {
                let at = self.declarations.enumeration_of(core);
                at.and_then(|at| self.enumerations.get(&at))
                    .cloned()
                    .unwrap_or_else(other)
            }
            _ => other(),
        }
    }

    /// The address of a value of the type `to`, or `None` when no declaration gives that type.
    /// The address of an array is that of its first element.
    fn address(&self, to: &Node) -> Option<Type> {
        let (core, constant) = peeled(to)?;
        if core.kind.starts_with("Function") {
            return Some(Type::Function);
        }
        if constant && core.kind == "BuiltinType" && core.ty.qual_type == "char" {
            return Some(Type::Text);
        }
        let mut to = self.read(to);
        while let Type::Array(element, _) = to {
            to = *element;
        }
        (!matches!(to, Type::Other(_))).then(|| Type::Address(Box::new(to), constant))
    }

    /// The result and the parameters of the function type that `node`, a `typedef` of the
    /// function's type, names, and whether it takes a variable number of arguments.
    pub(super) fn signature(&self, node: &Node) -> Option<Signature> {
        let (core, _) = peeled(node.inner.first()?)?;
        let (result, parameters) = core.inner.split_first()?;
        core.kind.starts_with("Function").then(|| Signature {
            result: self.read(result),
            parameters: parameters.iter().map(|p| self.read(p)).collect(),
            variadic: core.variadic,
        })
    }
}

/// The type of a function.
#[derive(Debug)]
pub(super) struct Signature {
    pub(super) result: Type,
    pub(super) parameters: Vec<Type>,
    /// Whether it takes a variable number of arguments.
    pub(super) variadic: bool,
}

/// `node` without the names, parentheses, qualifiers and attributes around it, and whether one of
/// the qualifiers is `const`. It is `None` for `va_list`, which each target makes of another type.
fn peeled(mut node: &Node) -> Option<(&Node, bool)> {
    let mut constant = false;
    loop {
        match node.kind.as_str() {
            "TypedefType" if node.decl.name == "__builtin_va_list" => return None,
            "QualType" => constant |= node.qualifiers.split(' ').any(|q| q == "const"),
            // An array that a parameter's type names is the address of its first element.
            "DecayedType" => {
                peeled(node.inner.first()?)?;
            }
            "TypedefType"
            | "ElaboratedType"
            | "ParenType"
            | "AttributedType"
            | "MacroQualifiedType"
            | "TypeOfExprType"
            | "TypeOfType"
            | "AdjustedType"
            | "CountAttributedType"
            | "PredefinedSugarType"
            | "UsingType" => {}
            _ => return Some((node, constant)),
        }
        // The last part is the type that the others only name.
        match node.inner.last() {
            Some(inner) => node = inner,
            None => return Some((node, constant)),
        }
    }
}
