//! What a function's release code allocates (builds.performance-report), by kind and line, as
//! [`super::costs`] places what it counts: the objects the code makes itself, the appends and
//! stores that may take more memory, the writes that copy what something else holds too, and the
//! calls of natives that allocate (facts.native-allocation), the built-in `show` among them,
//! which no source declares. A call of any other compiled code allocates what the report of the
//! function it calls gives. An object whose parts are all constants is static data, which the
//! code doesn't allocate.

use std::collections::HashSet;

use stilt_db::{Database, Program};
use stilt_hir::decls::prelude_item;
use stilt_mir::mir::{
    Arg, BOX, Callee, Const, Effects, Function, Operand, Runtime, Rvalue, Stmt, Terminator,
    UNIQUE_LIST, Views,
};
use stilt_mir::{FnRef, ImplRef, key_of};
use stilt_types::facts::Effect;
use stilt_types::promises::has;

use super::costs::Scope;

/// What an allocation makes or does, in the order the report gives them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Kind {
    /// A value of a recursive type.
    Value,
    /// A value of a recursive type in the memory of one that the code releases, which is new
    /// memory only when something else holds that one.
    InPlace,
    /// A closure.
    Closure,
    /// A list.
    List,
    /// A string.
    String,
    /// An append, which may take more memory for its list.
    Append,
    /// A store in a map, which may take more memory for it.
    MapStore,
    /// A write that copies what it writes to when something else holds it too.
    CopyIfShared,
    /// The state of a `for` over an iterator.
    Iterator,
    /// A handler that a `with` installs.
    Handler,
    /// The performance of an effect's operation.
    Performance,
    /// A dictionary of code that stays generic.
    Dictionary,
    /// A box of the words of a value, in code that stays generic.
    Box,
    /// A call of this native function.
    Native(String),
}

impl Kind {
    /// The kind as a record names it.
    pub(crate) fn name(&self) -> &'static str {
        match self {
            Kind::Value => "value",
            Kind::InPlace => "value-in-place",
            Kind::Closure => "closure",
            Kind::List => "list",
            Kind::String => "string",
            Kind::Append => "append",
            Kind::MapStore => "map-store",
            Kind::CopyIfShared => "copy-if-shared",
            Kind::Iterator => "iterator",
            Kind::Handler => "handler",
            Kind::Performance => "performance",
            Kind::Dictionary => "dictionary",
            Kind::Box => "box",
            Kind::Native(_) => "native",
        }
    }

    /// `n` of the kind, as the report for people says it.
    pub(crate) fn counted(&self, n: usize) -> String {
        let (one, many) = match self {
            Kind::Value => ("value", "values"),
            Kind::InPlace => ("value built in place", "values built in place"),
            Kind::Closure => ("closure", "closures"),
            Kind::List => ("list", "lists"),
            Kind::String => ("string", "strings"),
            Kind::Append => ("append", "appends"),
            Kind::MapStore => ("map store", "map stores"),
            Kind::CopyIfShared => ("copy if shared", "copies if shared"),
            Kind::Iterator => ("iterator's state", "iterators' states"),
            Kind::Handler => ("handler", "handlers"),
            Kind::Performance => ("performed operation", "performed operations"),
            Kind::Dictionary => ("dictionary", "dictionaries"),
            Kind::Box => ("box", "boxes"),
            Kind::Native(f) => {
                let calls = if n == 1 { "call" } else { "calls" };
                return format!("{n} {calls} of `{f}`");
            }
        };
        format!("{n} {}", if n == 1 { one } else { many })
    }
}

/// The allocations of the functions compiled for a function, its closures' among them, each
/// with its line, in the order of their lines. `compiled` names the functions that the build
/// compiles, so that a call of any other is a native's.
pub(crate) fn allocations<'f>(
    db: &Database,
    program: Program,
    (functions, compiled): (impl IntoIterator<Item = &'f Function>, &HashSet<FnRef>),
    scope: Scope,
) -> Vec<(u32, Kind)> {
    let mut out = Vec::new();
    for f in functions {
        // The C pops a list where it is when the code proves that nothing else holds it.
        let mut f = f.clone();
        stilt_mir::opt::in_place(&mut f);
        let mut line = scope.named;
        for b in &f.blocks {
            for s in &b.stmts {
                if let Stmt::At(word) = s {
                    line = scope.line(*word).unwrap_or(line);
                }
                out.extend(made(s).map(|kind| (line, kind)));
            }
            let native = called(&b.term).filter(|g| {
                shows(g)
                    || !compiled.contains(g)
                        && key_of(g).is_some_and(|key| has(db, program, Effect::Alloc, &key))
            });
            out.extend(native.map(|g| (line, Kind::Native(written(g)))));
        }
    }
    out.sort_unstable();
    out
}

/// What a statement allocates, if it does.
fn made(s: &Stmt) -> Option<Kind> {
    match s {
        Stmt::Assign(_, Rvalue::Alloc(tag, fields)) => {
            Some(object(*tag, fields.first().map(|(o, _)| o)))
        }
        Stmt::Assign(_, Rvalue::AllocIn(..)) => Some(Kind::InPlace),
        Stmt::Assign(_, Rvalue::FieldSlot { .. }) => Some(Kind::CopyIfShared),
        Stmt::Assign(_, Rvalue::Runtime(f, args)) | Stmt::Effect(f, args) => runtime(*f, args),
        _ => None,
    }
}

/// What a data object of this tag and first field is: a closure and a dictionary hold their code
/// first.
fn object(tag: u16, first: Option<&Operand>) -> Kind {
    if tag == BOX {
        return Kind::Box;
    }
    let Some(Operand::Const(Const::Code(code))) = first else {
        return Kind::Value;
    };
    match unspecialized(code) {
        FnRef::Entry(..) | FnRef::Forward(..) | FnRef::Shaped(..) => Kind::Dictionary,
        _ => Kind::Closure,
    }
}

/// The function that the code of an instance is made from, through the instances that instances
/// are made of, which `FnRef::generic` doesn't follow.
fn unspecialized(f: &FnRef) -> &FnRef {
    match f {
        FnRef::Specialized(g, _) | FnRef::Instance(g, _) => unspecialized(g),
        _ => f,
    }
}

/// What a function of the runtime that the code calls allocates, if it does. Those that give a
/// `bool`, a number or an order, and those that read, allocate nothing.
fn runtime(f: Runtime, args: &[Operand]) -> Option<Kind> {
    Some(match f {
        Runtime::ListNew | Runtime::ListSlice => Kind::List,
        Runtime::ListPush | Runtime::ListAppend => Kind::Append,
        Runtime::MapStore | Runtime::PropStore | Runtime::PropMap => Kind::MapStore,
        Runtime::Unique
        | Runtime::UniqueList
        | Runtime::ListSlot
        | Runtime::ListSlotAt
        | Runtime::ListPut
        | Runtime::InoutWords => Kind::CopyIfShared,
        Runtime::Concat
        | Runtime::Concat2
        | Runtime::Concat3
        | Runtime::Concat4
        | Runtime::ConcatOnto2
        | Runtime::ConcatOnto3
        | Runtime::ConcatOnto4
        | Runtime::ShowInt
        | Runtime::ShowFloat
        | Runtime::Quote
        | Runtime::FormatInt
        | Runtime::FormatFloat
        | Runtime::FormatFloatExact
        | Runtime::FormatText
        | Runtime::ListShow
        | Runtime::PackShow
        | Runtime::MapShow
        | Runtime::PropStr
        | Runtime::Views(Views::Show) => Kind::String,
        Runtime::Views(Views::State) => Kind::Iterator,
        Runtime::Effects(Effects::Enter) => Kind::Handler,
        // The closure that performs an operation, which keeps what a handler may resume.
        Runtime::Effects(Effects::Code) if matches!(args, [Operand::Const(Const::Word(0))]) => {
            Kind::Performance
        }
        Runtime::AllocData => Kind::Value,
        Runtime::MapHeld => Kind::Box,
        _ => return None,
    })
}

/// The function that a terminator calls directly, unless it pops a list that the code proves
/// nothing else holds, which the C does where the list is.
fn called(t: &Terminator) -> Option<&FnRef> {
    let Terminator::Call {
        callee: Callee::Direct(f),
        args,
        ..
    } = t
    else {
        return None;
    };
    let in_place = matches!(args.first(), Some(Arg::Borrow(Operand::Const(Const::Word(loc))))
        if loc & UNIQUE_LIST != 0);
    (!in_place).then_some(f)
}

/// Whether a function is the built-in `show` of a type, whose code the compiler writes.
fn shows(f: &FnRef) -> bool {
    let of = match unspecialized(f) {
        FnRef::Structural(t, ..) | FnRef::Shaped(t, _) => t,
        FnRef::Entry(of, _) => match &**of {
            ImplRef::Structural { trait_item, .. } => trait_item,
            ImplRef::Written { .. } => return false,
        },
        _ => return false,
    };
    *of == prelude_item("Show")
}

/// The name of a native as a program writes it: `List.sort` for one of the prelude's, and
/// `std.task.spawn` for one of a module.
fn written(f: &FnRef) -> String {
    if shows(f) {
        return "show".to_owned();
    }
    let name = f.to_string();
    match name.strip_prefix("std.prelude.") {
        Some(short) => short.to_owned(),
        None => name,
    }
}
