//! The natives of `std.c` and those that lend a list, which read and write values as C holds them
//! (c.element-types, c.lending-buffer and c.records): in place of the witness of their `T`, which
//! says how Stilt holds a value, compiled code passes a description of how C does, which
//! `stilt_runtime::c_layout` reads. `c.zero` compiles inline.
//!
//! A description is a word: the kind of one number, `bool` or address, or static data that gives
//! the sizes, the offsets and the parts of a struct or an array. It has each size and offset for
//! addresses of 8 bytes and of 4, so that the MIR of a function is the same for every target.

use stilt_hir::exports::CType;
use stilt_hir::foreign::{Form, Layout, is_c, layout};
use stilt_types::tast;
use stilt_types::ty::{Table, Ty, is_prelude};

use super::Lower;
use crate::FnRef;
use crate::mir::{Arg, Const, NumKind, Operand};

/// The kinds of a `bool` and of an address, after the numbers' ([`NumKind::code`]).
const BOOL: u64 = 10;
const ADDRESS: u64 = 11;

/// What a native reads of how C holds its `T`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// Nothing: it takes or gives an address alone, whatever `T` is.
    Nothing,
    /// The size alone, by which it moves an address.
    Size,
    /// Each part.
    Parts,
}

/// What the native `f` reads of how C holds its first type argument, if it is one of the natives
/// that read memory as C does.
fn reads(f: &FnRef) -> Option<Reads> {
    match f {
        FnRef::Function(item) if is_c(item, "null") => Some(Reads::Nothing),
        FnRef::Member(owner, name) if is_c(owner, "Ptr") => Some(match &**name {
            "offset" => Reads::Size,
            "read" | "write" | "read_list" => Reads::Parts,
            _ => Reads::Nothing,
        }),
        FnRef::Member(owner, name) if is_prelude(owner, "List") => {
            matches!(&**name, "with_ptr" | "with_mut_ptr").then_some(Reads::Parts)
        }
        _ => None,
    }
}

/// The kind of a number, a `bool` or an address.
fn kind(t: CType) -> u64 {
    match t {
        CType::I8 => NumKind::I8.code(),
        CType::I16 => NumKind::I16.code(),
        CType::I32 => NumKind::I32.code(),
        CType::I64 => NumKind::I64.code(),
        CType::U8 => NumKind::U8.code(),
        CType::U16 => NumKind::U16.code(),
        CType::U32 => NumKind::U32.code(),
        CType::U64 => NumKind::U64.code(),
        CType::F32 => NumKind::F32.code(),
        CType::F64 => NumKind::F64.code(),
        CType::Bool => BOOL,
        CType::Ptr => ADDRESS,
    }
}

/// The words that hold a value of the layout in compiled code: one for each number, `bool` or
/// address in it.
fn words(l: &Layout) -> u64 {
    match &l.form {
        Form::Scalar(_) => 1,
        Form::Elements(each, n) => words(each) * n,
        Form::Members(members) => members.iter().map(|m| words(&m.layout)).sum(),
    }
}

/// The description of a type that C holds as `wide` where addresses are of 8 bytes, and as
/// `narrow` where they are of 4.
fn parts(wide: &Layout, narrow: &Layout) -> Const {
    let fields = |count: u64, rest: Vec<Const>| {
        let first = [count, wide.size, narrow.size, words(wide)].map(Const::Word);
        let all = first.into_iter().chain(rest);
        // The data that a field points at is static, as every constant's is.
        let all = all.map(|c| {
            let heap = matches!(c, Const::Data(..));
            (c, heap)
        });
        Const::Data(0, all.collect())
    };
    match (&wide.form, &narrow.form) {
        (Form::Scalar(t), _) => Const::Word(kind(*t)),
        (Form::Elements(each, n), Form::Elements(narrow, _)) => {
            fields(0, vec![Const::Word(*n), parts(each, narrow)])
        }
        (Form::Members(members), Form::Members(narrow)) => {
            let rest = members.iter().zip(narrow).flat_map(|(w, n)| {
                let offsets = [w.offset, n.offset].map(Const::Word);
                offsets.into_iter().chain([parts(&w.layout, &n.layout)])
            });
            fields(members.len() as u64, rest.collect())
        }
        _ => unreachable!("a type is a struct or an array whatever the width of addresses"),
    }
}

/// The description that a native which reads the size alone takes: the fields before the parts.
fn sizes(wide: &Layout, narrow: &Layout) -> Const {
    if let Form::Scalar(t) = wide.form {
        return Const::Word(kind(t));
    }
    let fields = [0, wide.size, narrow.size].map(|w| (Const::Word(w), false));
    Const::Data(0, fields.to_vec())
}

impl Lower<'_> {
    /// The hidden arguments of a native that reads memory as C does, for its type arguments
    /// `targs`, if `f` is one: how C holds the first, then the witnesses of the rest. A type that
    /// C doesn't hold is an error, at a call that never runs.
    pub(crate) fn c_hidden(&mut self, f: &FnRef, targs: &[Ty]) -> Option<Vec<Arg>> {
        let reads = reads(f)?;
        let (t, rest) = targs.split_first()?;
        let described = |lower: &Self, make: fn(&Layout, &Layout) -> Const| {
            let t = Table::default().to_hir(t)?;
            let decls = lower.decls();
            Some(make(&*layout(&decls, &t, 8)?, &*layout(&decls, &t, 4)?))
        };
        let held = match reads {
            Reads::Nothing => None,
            Reads::Size => described(self, sizes),
            Reads::Parts => described(self, parts),
        };
        let held = Operand::Const(held.unwrap_or(Const::Word(0)));
        let mut hidden = vec![Arg::Borrow(held)];
        for t in rest {
            hidden.push(Arg::Borrow(self.witness(t)));
        }
        Some(hidden)
    }

    /// `c.zero()`, if `callee` names it: the value of type `ty` whose words are all 0, as C holds
    /// it in bytes that are all 0 (c.module-std-c).
    pub(crate) fn zero_call(&mut self, callee: &tast::Callee, ty: &Ty) -> Option<Vec<Operand>> {
        match callee {
            tast::Callee::Function(item) if is_c(item, "zero") => Some(self.zeros(ty)),
            _ => None,
        }
    }

    /// `c.zero` in the code of a function used as a value, if `f` names it.
    pub(crate) fn inline_zero(&mut self, f: &FnRef, ty: &Ty) -> Option<Vec<Operand>> {
        match f {
            FnRef::Function(item) if is_c(item, "zero") => Some(self.zeros(ty)),
            _ => None,
        }
    }
}
