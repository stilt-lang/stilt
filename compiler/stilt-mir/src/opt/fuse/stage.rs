//! What a stage's code can do, for whether moving it is unobservable: the sites of the facts
//! that its operations are (facts.inferred-facts), read from the code itself after inlining, and
//! the locals it reads and writes.
//!
//! An operation that can panic, an integer's overflow among them, is a site of `panic` or
//! `overflow` unless verification proves its check ([`crate::mir::PROVED_CHECK`] and
//! [`crate::mir::PROVED_OVERFLOW`], builds.dropped-checks) or the optimizer has made it a form
//! that checks nothing. A call, a function of the runtime that runs the program's code or reaches
//! outside it, a `when`, and an inner loop are taken as anything: a site of an effect, of `locks`
//! or of `div`. Allocating is no site that matters (builds.same-meaning).

use std::collections::BTreeSet;

use crate::mir::{
    Callee, Const, Function, Local, NumKind, Operand, PROVED_CHECK, PROVED_OVERFLOW, Prim, Runtime,
    Rvalue, Stmt, Terminator, value_in_memory,
};

/// How much a stage's code can do that a program observes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Kind {
    /// Nothing: it ends, panics on no input, performs nothing and holds nothing.
    Pure,
    /// It can panic, or overflow an integer, and does nothing else.
    Fails,
    /// Anything else, or what isn't known.
    Unknown,
}

/// What a stage's code does: its kind, the locals it reads and writes, and whether it can leave
/// the function, by a return or a raise.
#[derive(Debug)]
pub(super) struct Stage {
    pub(super) kind: Kind,
    /// Whether an operation relies on what a test or a proof before it found, as an element read
    /// without its check does, so that it isn't defined where that doesn't hold.
    pub(super) trusts: bool,
    pub(super) reads: BTreeSet<Local>,
    pub(super) writes: BTreeSet<Local>,
    pub(super) leaves: bool,
    /// The pointers it reads or writes through, each of which it must take itself, so that the
    /// local it points to is among those it reads and writes.
    pointers: BTreeSet<Local>,
}

impl Stage {
    /// The stage of the statements of `blocks` that `keep` keeps, and their terminators.
    pub(super) fn of(f: &Function, blocks: &[usize], keep: &dyn Fn(usize, usize) -> bool) -> Self {
        let mut stage = Stage {
            kind: Kind::Pure,
            trusts: false,
            reads: BTreeSet::new(),
            writes: BTreeSet::new(),
            leaves: false,
            pointers: BTreeSet::new(),
        };
        for &b in blocks {
            for (i, s) in f.blocks[b].stmts.iter().enumerate() {
                if keep(b, i) {
                    stage.stmt(f, s);
                }
            }
            stage.term(&f.blocks[b].term);
        }
        if !stage.pointers.is_subset(&stage.writes) {
            stage.at_least(Kind::Unknown);
        }
        stage
    }

    fn pointer(&mut self, o: &Operand) {
        if let Operand::Local(l) = o {
            self.pointers.insert(*l);
        }
    }

    fn at_least(&mut self, kind: Kind) {
        self.kind = self.kind.max(kind);
    }

    fn read(&mut self, o: &Operand) {
        if let Operand::Local(l) = o {
            self.reads.insert(*l);
        }
    }

    fn stmt(&mut self, f: &Function, s: &Stmt) {
        match s {
            Stmt::Assign(d, r) => {
                self.writes.insert(*d);
                self.rvalue(f, r);
            }
            Stmt::Effect(op, args) => {
                for a in args {
                    self.read(a);
                }
                self.runtime(*op, args);
            }
            // A write through a pointer writes a local that the pointer's statement names; a
            // pointer taken by the stage itself is a `SlotOf` it reads, as `rvalue` counts it.
            Stmt::Store { slot, value, .. } => {
                self.pointer(slot);
                self.read(value);
            }
            Stmt::At(_) | Stmt::Count(..) => {}
            Stmt::ReleaseConstants | Stmt::Dup(_) | Stmt::Drop(_) => self.at_least(Kind::Unknown),
        }
    }

    fn rvalue(&mut self, f: &Function, r: &Rvalue) {
        r.operands().into_iter().for_each(|o| self.read(o));
        match r {
            Rvalue::Prim(p, args, loc) => {
                let kind = prim(*p, args, loc);
                self.trusts |= kind != prim(*p, args, &Operand::word(0)) || unguarded(*p, args);
                self.at_least(kind);
            }
            Rvalue::Runtime(op, args) => self.runtime(*op, args),
            Rvalue::Load(p) | Rvalue::Offset(p, _) | Rvalue::FieldSlot { slot: p, .. } => {
                self.pointer(p);
            }
            // A pointer to a word of a value in memory lets the stage read and write all of them.
            Rvalue::SlotOf(l) => {
                let words = value_in_memory(f, *l).filter_map(|w| u32::try_from(w).ok());
                for word in words.map(Local) {
                    self.reads.insert(word);
                    self.writes.insert(word);
                }
            }
            // A constant whose computation can panic panics where it is first read.
            Rvalue::Constant(.., total) if !total => self.at_least(Kind::Fails),
            _ => {}
        }
    }

    fn runtime(&mut self, op: Runtime, args: &[Operand]) {
        let slot = match op {
            Runtime::Unique
            | Runtime::UniqueList
            | Runtime::ListAppend
            | Runtime::ListSlotAt
            | Runtime::ListElementAt
            | Runtime::StorePacked
            | Runtime::InoutWords => args.first(),
            Runtime::ListSlot | Runtime::ListElement => args.get(1),
            _ => None,
        };
        if let Some(p) = slot {
            self.pointer(p);
        }
        self.trusts |= match op {
            Runtime::ListAt
            | Runtime::ListSlotAt
            | Runtime::ListElementAt
            | Runtime::ListSlice
            | Runtime::MapKeyAt
            | Runtime::MapValueAt
            | Runtime::MapWord
            | Runtime::MapHeld => true,
            Runtime::ListIndex | Runtime::ListSlot | Runtime::ListElement => proved(&args[0]).0,
            _ => false,
        };
        self.at_least(runtime(op, args));
    }

    fn term(&mut self, t: &Terminator) {
        t.operands().into_iter().for_each(|o| self.read(o));
        match t {
            Terminator::Goto(_)
            | Terminator::Branch { .. }
            | Terminator::Switch { .. }
            | Terminator::Unreachable => {}
            Terminator::Return(_) | Terminator::Raise(_) => self.leaves = true,
            Terminator::Panic { .. } => self.at_least(Kind::Fails),
            Terminator::Call {
                callee,
                dest,
                raised,
                ..
            } => {
                self.writes.extend(dest);
                if raised.is_some() || !matches!(callee, Callee::Direct(g) if is_list_new(g)) {
                    self.at_least(Kind::Unknown);
                }
            }
        }
    }
}

/// Whether `g` is the standard library's `List.new`, a native that only allocates.
pub(super) fn is_list_new(g: &crate::FnRef) -> bool {
    matches!(g, crate::FnRef::Member(owner, name)
        if &*owner.home == "std.prelude" && &*owner.name == "List" && &**name == "new")
}

/// The proved marks of a location word.
fn proved(loc: &Operand) -> (bool, bool) {
    match loc {
        Operand::Const(Const::Word(w)) => (w & PROVED_CHECK != 0, w & PROVED_OVERFLOW != 0),
        _ => (false, false),
    }
}

/// Whether a primitive operation can panic: integer arithmetic that can overflow, a division by
/// a divisor that can be 0, or for a signed one -1, and a shift by an amount that can be out of
/// range (numbers.integer-panics; effects.overflow-effect and effects.panicking-operations).
fn prim(p: Prim, args: &[Operand], loc: &Operand) -> Kind {
    let (check, overflow) = proved(loc);
    let fails = match p {
        Prim::Add(k) | Prim::AddUp(k) | Prim::Sub(k) | Prim::Mul(k) => !k.is_float() && !overflow,
        Prim::Neg(k) | Prim::Abs(k) => k.is_signed() && !overflow,
        Prim::Div(k) | Prim::Rem(k) => !k.is_float() && !divisor_safe(k, &args[1], check, overflow),
        Prim::Shl(k) | Prim::Shr(k) => !overflow && !shift_safe(k, &args[1]),
        _ => false,
    };
    if fails { Kind::Fails } else { Kind::Pure }
}

/// Whether `p` is a division that the optimizer has proved to need no check, by a divisor that
/// isn't a constant: by 0, it isn't defined.
fn unguarded(p: Prim, args: &[Operand]) -> bool {
    matches!(p, Prim::DivByPositive(k) | Prim::RemByPositive(k)
        if !divisor_safe(k, &args[1], false, false))
}

/// Whether dividing by `d` can't panic.
fn divisor_safe(k: NumKind, d: &Operand, check: bool, overflow: bool) -> bool {
    match d {
        Operand::Const(Const::Word(w)) => *w != 0 && (!k.is_signed() || *w != u64::MAX),
        _ => check && (!k.is_signed() || overflow),
    }
}

/// Whether shifting by `amount` can't panic.
fn shift_safe(k: NumKind, amount: &Operand) -> bool {
    matches!(amount, Operand::Const(Const::Word(w)) if *w < u64::from(k.bits()))
}

/// What a function of the runtime can do: those that only read, allocate or build values are
/// pure, those that check an index can panic, and any other, which may run the program's code,
/// reach outside it or hold shared values, is unknown.
fn runtime(op: Runtime, args: &[Operand]) -> Kind {
    match op {
        Runtime::ListIndex | Runtime::ListSlot | Runtime::ListElement => {
            if proved(&args[0]).0 {
                Kind::Pure
            } else {
                Kind::Fails
            }
        }
        Runtime::AllocData
        | Runtime::Unique
        | Runtime::UniqueList
        | Runtime::ListNew
        | Runtime::ListPush
        | Runtime::ListAppend
        | Runtime::ListLen
        | Runtime::ListAt
        | Runtime::ListSlotAt
        | Runtime::ListElementAt
        | Runtime::StorePacked
        | Runtime::Shape
        | Runtime::ShapeParts
        | Runtime::ShapeHeap
        | Runtime::MapNext
        | Runtime::MapKeyAt
        | Runtime::MapValueAt
        | Runtime::MapWord
        | Runtime::MapDefault
        | Runtime::MapHeld
        | Runtime::InoutWords
        | Runtime::ListSlice
        | Runtime::StrEq
        | Runtime::Same
        | Runtime::StrCompare
        | Runtime::HashStart
        | Runtime::HashMix
        | Runtime::HashWord
        | Runtime::HashStr
        | Runtime::FormatInt
        | Runtime::FormatFloat
        | Runtime::FormatFloatExact
        | Runtime::FormatText
        | Runtime::Concat
        | Runtime::Concat2
        | Runtime::Concat3
        | Runtime::Concat4
        | Runtime::ConcatOnto2
        | Runtime::ConcatOnto3
        | Runtime::ConcatOnto4
        | Runtime::ShowInt
        | Runtime::IntValid
        | Runtime::IntParse
        | Runtime::ShowFloat
        | Runtime::ShowBool
        | Runtime::Quote => Kind::Pure,
        _ => Kind::Unknown,
    }
}
