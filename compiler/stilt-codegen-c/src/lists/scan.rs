//! What a function's code says of its lists before it is emitted: which places and locals
//! hold lists, and where each pointer points.

use stilt_mir::mir::{
    Arg, Callee, Function, Local, Operand, ParamMode, Prim, Runtime, Rvalue, Shared, Stmt,
    Terminator, later_word, value_in_memory,
};

use super::list_member;

/// Whether each local is named as a list: a place that a list operation reaches through a
/// pointer to it or reads, or a local that one reads, directly or as a copy of a place's value.
pub(super) fn named_lists(f: &Function, origin: &[Origin], slot: &[bool]) -> Vec<bool> {
    let mut lists = vec![false; f.locals.len()];
    let mut mark = |o: &Operand, through: bool| {
        let Some(l) = o.local().map(|l| l.0 as usize) else {
            return;
        };
        match (through, origin[l]) {
            (true, Origin::Place(p)) => lists[p] = true,
            (true, _) => {}
            (false, _) => lists[l] = true,
        }
    };
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        match s {
            Stmt::Assign(_, Rvalue::Runtime(f, args)) | Stmt::Effect(f, args) => match f {
                Runtime::ListIndex | Runtime::ListGet => mark(&args[1], false),
                Runtime::ListAt | Runtime::ListLen | Runtime::ListPush => mark(&args[0], false),
                Runtime::ListSlot | Runtime::ListElement => mark(&args[1], true),
                Runtime::ListSlotAt | Runtime::ListElementAt | Runtime::ListAppend => {
                    mark(&args[0], true);
                }
                _ => {}
            },
            _ => {}
        }
    }
    for t in f.blocks.iter().map(|b| &b.term) {
        if let Terminator::Call {
            callee: Callee::Direct(f),
            args,
            ..
        } = t
            && let Some(Arg::Borrow(o) | Arg::Ref(o)) = args.get(2)
            && list_member(f, &["len", "is_empty", "pop"])
        {
            let through = matches!(args.get(2), Some(Arg::Ref(_)));
            mark(o, through);
        }
    }
    // A place whose value a local named as a list reads holds lists too.
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        let Stmt::Assign(d, r) = s else { continue };
        let read = match r {
            Rvalue::Use(Operand::Local(p)) if slot[p.0 as usize] => Some(p.0 as usize),
            Rvalue::Load(pointer) => pointer.local().and_then(|l| match origin[l.0 as usize] {
                Origin::Place(p) => Some(p),
                _ => None,
            }),
            _ => None,
        };
        if let Some(p) = read
            && lists[d.0 as usize]
        {
            lists[p] = true;
        }
    }
    lists
}

/// Where a pointer points, as far as the header locals need to know.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Origin {
    /// To the word of this local, or to the caller's slot of this `inout` parameter: a place.
    Place(usize),
    /// Somewhere in the words of the value whose first word is this local's.
    Within(usize),
    /// Into an object, or into a value of the caller's that no parameter names as a place: at
    /// no place of the function.
    Apart,
    /// Anywhere: the pointer comes from code that this doesn't follow.
    Unknown,
}

impl Origin {
    /// Where a pointer that is one or the other points.
    fn or(self, other: Origin, f: &Function) -> Origin {
        match (self, other) {
            (a, b) if a == b => a,
            (Origin::Place(a) | Origin::Within(a), Origin::Place(b) | Origin::Within(b))
                if in_memory(f, a) && in_memory(f, b) && within(f, a) == within(f, b) =>
            {
                within(f, a)
            }
            _ => Origin::Unknown,
        }
    }
}

/// Where each local points, if it is a pointer. An `inout` parameter points to its caller's
/// slot, which is a place of its own, named by the parameter: no other argument overlaps it
/// (modes.overlapping-inout) and closures capture by copy (expressions.capture), so while the
/// call runs nothing reaches the slot but through the parameter. A parameter from which another
/// pointer is made is no place, since its memory is then reached by two names.
pub(super) fn origins(f: &Function) -> Vec<Origin> {
    let mut origin: Vec<Option<Origin>> = vec![None; f.locals.len()];
    let mut shared = vec![false; f.locals.len()];
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        if let Stmt::Assign(_, r @ (Rvalue::Use(_) | Rvalue::Offset(..) | Rvalue::Prim(..))) = s {
            for l in r.operands().into_iter().filter_map(Operand::local) {
                shared[l.0 as usize] = true;
            }
        }
    }
    for t in f.blocks.iter().map(|b| &b.term) {
        if let Terminator::Call { dest, raised, .. } = t {
            for d in dest.iter().chain(raised.iter().flat_map(|(e, _)| e)) {
                origin[d.0 as usize] = Some(Origin::Unknown);
            }
        }
    }
    for p in &f.params {
        let l = p.local.0 as usize;
        origin[l] = Some(match p.mode {
            ParamMode::Ref if shared[l] => Origin::Apart,
            ParamMode::Ref => Origin::Place(l),
            _ => Origin::Unknown,
        });
    }
    // A pointer made from another waits for that one's: each pass settles one more, and none
    // goes back, so the passes end.
    let mut changed = true;
    while changed {
        changed = false;
        for s in f.blocks.iter().flat_map(|b| &b.stmts) {
            let Stmt::Assign(d, r) = s else { continue };
            let Some(to) = made(f, &origin, r) else {
                continue;
            };
            let slot = &mut origin[d.0 as usize];
            let new = slot.map_or(to, |before| before.or(to, f));
            if *slot != Some(new) {
                *slot = Some(new);
                changed = true;
            }
        }
    }
    (origin.into_iter())
        .map(|o| o.unwrap_or(Origin::Unknown))
        .collect()
}

/// Where the pointer that `r` makes points, once what it is made from is known.
fn made(f: &Function, origin: &[Option<Origin>], r: &Rvalue) -> Option<Origin> {
    let of = |o: &Operand| {
        o.local()
            .map_or(Some(Origin::Unknown), |l| origin[l.0 as usize])
    };
    Some(match r {
        Rvalue::SlotOf(l) => word_of(f, l.0 as usize, 0),
        Rvalue::Use(o) => of(o)?,
        Rvalue::Offset(o, words) => match of(o)? {
            Origin::Place(l) if in_memory(f, l) => word_of(f, l, *words as usize),
            Origin::Place(_) => Origin::Apart,
            other => other,
        },
        // An element of an array at an index that the program computes.
        Rvalue::Prim(Prim::AddWrap(_), args, _) => match of(&args[0])? {
            Origin::Place(l) if in_memory(f, l) => within(f, l),
            Origin::Place(_) => Origin::Apart,
            other => other,
        },
        Rvalue::FieldSlot { .. }
        | Rvalue::Runtime(
            Runtime::ListSlot
            | Runtime::ListSlotAt
            | Runtime::ListElement
            | Runtime::ListElementAt
            | Runtime::Shared(Shared::Place),
            _,
        ) => Origin::Apart,
        _ => Origin::Unknown,
    })
}

/// Whether the local `l` lives in memory.
fn in_memory(f: &Function, l: usize) -> bool {
    f.locals[l].slot
}

/// The place `words` words past the word of the local `l`, in the memory of its value.
fn word_of(f: &Function, l: usize, words: usize) -> Origin {
    let to = later_word(f, local(l), words);
    to.map_or(within(f, l), |to| Origin::Place(to.0 as usize))
}

/// Somewhere in the value in memory of which the local `l` holds a part.
fn within(f: &Function, l: usize) -> Origin {
    Origin::Within(value_in_memory(f, local(l)).start)
}

fn local(l: usize) -> Local {
    Local(u32::try_from(l).expect("under 4G locals"))
}
