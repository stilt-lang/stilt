//! The types with which WebAssembly calls a C function (c.linked-functions): a call there passes
//! the types of the function itself, whatever its declaration says.

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

use stilt_mir::mir::{Callee, Function, Terminator};
use stilt_mir::{CType, FnRef, Foreign};

/// A type of WebAssembly that a C function takes or gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmType {
    /// An address, a `bool` and an integer of at most 32 bits.
    I32,
    /// An integer of 64 bits.
    I64,
    /// `f32`.
    F32,
    /// `f64`.
    F64,
}

impl WasmType {
    /// The type that holds a value of the C type `t`.
    #[must_use]
    pub fn of(t: CType) -> Self {
        match t {
            CType::I64 | CType::U64 => Self::I64,
            CType::F32 => Self::F32,
            CType::F64 => Self::F64,
            CType::I8
            | CType::I16
            | CType::I32
            | CType::U8
            | CType::U16
            | CType::U32
            | CType::Bool
            | CType::Ptr => Self::I32,
        }
    }

    /// Its C type.
    pub(crate) fn c_type(self) -> &'static str {
        match self {
            Self::I32 => "__UINT32_TYPE__",
            Self::I64 => "__UINT64_TYPE__",
            Self::F32 => "float",
            Self::F64 => "double",
        }
    }
}

impl fmt::Display for WasmType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "f32",
            Self::F64 => "f64",
        })
    }
}

/// The types of a function of WebAssembly: its parameters', and its result's if it gives one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Signature {
    /// Its parameters' types, in order.
    pub params: Vec<WasmType>,
    /// Its result's type.
    pub result: Option<WasmType>,
}

impl Signature {
    /// The types of a foreign function as it is declared.
    #[must_use]
    pub fn of(c: &Foreign) -> Self {
        Self {
            params: c.params.iter().map(|&t| WasmType::of(t)).collect(),
            result: c.result.map(WasmType::of),
        }
    }

    /// Whether a call of a function of these types, declared with the types `declared`, reaches it:
    /// each argument that both have is of one type, and so is a result that both have.
    #[must_use]
    pub fn takes(&self, declared: &Self) -> bool {
        self.params
            .iter()
            .zip(&declared.params)
            .all(|(a, b)| a == b)
            && (self.result.zip(declared.result)).is_none_or(|(a, b)| a == b)
    }
}

impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("(")?;
        for (i, t) in self.params.iter().enumerate() {
            write!(f, "{}{t}", if i == 0 { "" } else { ", " })?;
        }
        match self.result {
            Some(t) => write!(f, ") -> {t}"),
            None => f.write_str(") -> ()"),
        }
    }
}

/// The foreign functions that `functions` call, whether a run reaches the call or not.
#[must_use]
pub fn called(functions: &[Arc<Function>]) -> BTreeSet<&Foreign> {
    (functions.iter().flat_map(|f| &f.blocks))
        .filter_map(|b| match &b.term {
            Terminator::Call {
                callee: Callee::Direct(FnRef::Foreign(c)),
                ..
            } => Some(&**c),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{Signature, WasmType};

    /// The types that `text` gives: a letter for each parameter, then the result's after `>`.
    fn types(text: &str) -> Signature {
        let (params, result) = text.split_once('>').expect("a result");
        let letter = |c: char| match c {
            'i' => WasmType::I32,
            'l' => WasmType::I64,
            'f' => WasmType::F32,
            _ => WasmType::F64,
        };
        Signature {
            params: params.chars().map(letter).collect(),
            result: result.chars().next().map(letter),
        }
    }

    /// A call reaches a function when what both have is of one type, whichever has more
    /// (c.linked-functions).
    #[test]
    fn a_call_reaches_a_function_whose_shared_types_are_its_own() {
        for (function, declared, reaches) in [
            ("i>i", "i>i", true),
            ("i>i", "ii>i", true),
            ("iii>i", "ii>i", true),
            ("i>i", "i>", true),
            ("i>", "i>i", true),
            (">", "ild>f", true),
            ("i>i", "i>l", false),
            ("i>i", "l>i", false),
            ("i>i", "d>", false),
            ("ii>i", "il>i", false),
        ] {
            assert_eq!(
                types(function).takes(&types(declared)),
                reaches,
                "{function} declared {declared}"
            );
        }
    }

    #[test]
    fn a_signature_is_shown_with_its_result() {
        assert_eq!(types("il>d").to_string(), "(i32, i64) -> f64");
        assert_eq!(types(">").to_string(), "() -> ()");
    }
}
