//! The memory of a list that an assignment replaces, kept for the next list that the function
//! copies. A loop that starts each turn from the same list, as `var perm = perm1` does before it
//! writes `perm`, would otherwise free the last turn's list and allocate as large a one, each
//! turn. The function keeps the list in a local, its *spare*, where the assignment would release
//! it, and the copy that a write makes takes the spare's memory instead of new memory
//! (`spares.h`).
//!
//! Nothing can tell, whatever reads the lists before or after:
//!
//! 1. a list is kept only when the assignment gives up its last reference, so nothing reads it
//!    again. The test is made at each assignment, so it holds at each turn of an outer loop too,
//!    whatever the turn before did;
//! 2. a list is copied only where a write finds that something else holds it, as without a
//!    spare, and into the spare only when it has room, which each copy tests. The copy ends
//!    before anything else runs, so no list is ever read half copied;
//! 3. the elements hold no heap word, which their shape, a constant, tells, so that neither
//!    keeping a list nor writing over its elements has anything to release or to count;
//! 4. the spare is released before anything that may ask for memory or run other code, and where
//!    the function returns or raises. So a program holds no more than without it whenever it
//!    asks for memory, and runs out no sooner (cycles.freeing), and a body that a handler
//!    abandons holds no spare.

use std::collections::BTreeSet;

use stilt_mir::mir::{Callee, Function, Local, Operand, Runtime, Rvalue, Stmt, Terminator};
use stilt_mir::shape;

use crate::lists::{Lists, inline_read};
use crate::runtime::constant;

/// The fast paths of a function that keeps a spare, which follow those of `stilt.h`.
pub(crate) const FAST_PATHS: &str = include_str!("spares.h");

/// Where a statement is: its block and its place there, one past the last for the terminator.
type At = (usize, usize);

/// A function's spare: the statements that give it a list, and the lists that take its memory.
#[derive(Debug)]
pub(crate) struct Spare {
    /// The size of an element of the lists it serves.
    pub(crate) size: u64,
    /// The releases that keep the list instead.
    sites: BTreeSet<At>,
    /// What the spare is released before.
    releases: BTreeSet<At>,
    /// The places of lists of the same elements, whose copies take the spare's memory.
    places: Vec<bool>,
}

impl Spare {
    /// The spare of `f`, if it has a site for one: for the elements of its first site.
    pub(crate) fn of(f: &Function, lists: &Lists) -> Option<Self> {
        let shapes = shapes(f, lists);
        let serves =
            |shape: u64| -> Vec<bool> { (shapes.iter()).map(|s| *s == Some(shape)).collect() };
        let sites: Vec<(At, u64)> = (f.blocks.iter().enumerate())
            .flat_map(|(b, block)| (0..block.stmts.len()).map(move |i| (b, i)))
            .filter_map(|(b, i)| {
                let p = replaced(&f.blocks[b].stmts, i)?;
                let shape = shapes[p.0 as usize]?;
                let copied = reaches_a_copy(f, lists, &serves(shape), (b, i + 1));
                (copied && reached(f, b).contains(&b)).then_some(((b, i), shape))
            })
            .collect();
        let &(_, shape) = sites.first()?;
        let places = serves(shape);
        let sites = (sites.into_iter())
            .filter(|(_, s)| *s == shape)
            .map(|(at, _)| at)
            .collect();
        Some(Self {
            size: shape::size(shape),
            releases: releases(f, lists, &places, &sites),
            sites,
            places,
        })
    }

    /// Whether the release at `at` keeps the list instead.
    pub(crate) fn keeps(&self, at: At) -> bool {
        self.sites.contains(&at)
    }

    /// Whether the spare is released before what is at `at`.
    pub(crate) fn released_before(&self, at: At) -> bool {
        self.releases.contains(&at)
    }

    /// Whether a copy of the list that place `p` holds takes the spare's memory.
    pub(crate) fn serves(&self, p: usize) -> bool {
        self.places[p]
    }
}

/// Where the spare is released: before each statement and terminator that may ask for memory or
/// run other code, and each end of the function, that it may hold a list at. Which blocks it may
/// hold one at the start of is a forward analysis, the union over their predecessors.
fn releases(f: &Function, lists: &Lists, places: &[bool], sites: &BTreeSet<At>) -> BTreeSet<At> {
    let mut out = BTreeSet::new();
    let mut holds = vec![false; f.blocks.len()];
    let mut todo: Vec<usize> = sites.iter().map(|&(b, _)| b).collect();
    while let Some(b) = todo.pop() {
        let block = &f.blocks[b];
        let mut held = holds[b];
        for (i, s) in block.stmts.iter().enumerate() {
            if held && asks(s, lists, places) {
                out.insert((b, i));
                held = false;
            }
            held |= sites.contains(&(b, i));
        }
        if held && leaves(&block.term) {
            out.insert((b, block.stmts.len()));
            held = false;
        }
        for s in block.term.successors() {
            let s = s.0 as usize;
            if held && !std::mem::replace(&mut holds[s], true) {
                todo.push(s);
            }
        }
    }
    out
}

/// Whether a path from `from` reaches a write that may copy a list of `places` before it asks
/// for memory otherwise.
fn reaches_a_copy(f: &Function, lists: &Lists, places: &[bool], from: At) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = vec![from];
    while let Some((b, i)) = todo.pop() {
        let block = &f.blocks[b];
        let ends =
            (block.stmts[i..].iter()).find(|s| writes(s, lists, places) || asks(s, lists, places));
        match ends {
            Some(s) if writes(s, lists, places) => return true,
            None if !leaves(&block.term) => {
                let next = block.term.successors().into_iter().map(|s| s.0 as usize);
                todo.extend(next.filter(|&s| seen.insert(s)).map(|s| (s, 0)));
            }
            _ => {}
        }
    }
    false
}

/// Whether a statement may ask for memory or run other code, but for the copy of a list of
/// `places`, which takes the spare first.
fn asks(s: &Stmt, lists: &Lists, places: &[bool]) -> bool {
    match s {
        Stmt::Assign(_, Rvalue::Runtime(f, _)) | Stmt::Effect(f, _) => {
            let reads = matches!(
                f,
                Runtime::ListLen
                    | Runtime::ListAt
                    | Runtime::ListIndex
                    | Runtime::ListElement
                    | Runtime::ListElementAt
                    | Runtime::StorePacked
            );
            !reads && !writes(s, lists, places)
        }
        Stmt::Assign(_, r) => matches!(
            r,
            Rvalue::Alloc(..)
                | Rvalue::AllocIn(..)
                | Rvalue::FieldSlot { .. }
                | Rvalue::Constant(..)
        ),
        _ => false,
    }
}

/// Whether a terminator ends the function or runs other code, rather than read a list or go to
/// a block.
fn leaves(t: &Terminator) -> bool {
    match t {
        Terminator::Return(_) | Terminator::Raise(_) => true,
        Terminator::Call { callee, .. } => !matches!(callee, Callee::Direct(f) if inline_read(f)),
        _ => false,
    }
}

/// The shape of the elements of the list that each place holds, for a place through which the
/// function writes elements that hold no heap word, all of one constant shape.
fn shapes(f: &Function, lists: &Lists) -> Vec<Option<u64>> {
    let mut shapes: Vec<Option<u64>> = vec![None; f.locals.len()];
    let mut mixed = BTreeSet::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        let Some((slot, Some(elem))) = written(s) else {
            continue;
        };
        let Some(p) = lists.place_of(slot) else {
            continue;
        };
        let shape = constant(elem).filter(|s| s & shape::HEAP == 0);
        if shape.is_none() || shapes[p].is_some_and(|known| Some(known) != shape) {
            mixed.insert(p);
        }
        shapes[p] = shape;
    }
    for p in mixed {
        shapes[p] = None;
    }
    shapes
}

/// The pointer to the place whose list a statement writes or makes unique to write it, and the
/// shape of the element it writes, if it says it.
fn written(s: &Stmt) -> Option<(&Operand, Option<&Operand>)> {
    let (Stmt::Assign(_, Rvalue::Runtime(f, args)) | Stmt::Effect(f, args)) = s else {
        return None;
    };
    match (f, args.as_slice()) {
        (Runtime::ListSlot | Runtime::ListElement, [_, slot, _, elem])
        | (Runtime::ListSlotAt | Runtime::ListElementAt, [slot, _, elem]) => {
            Some((slot, Some(elem)))
        }
        (Runtime::UniqueList, [slot]) => Some((slot, None)),
        _ => None,
    }
}

/// Whether a statement may copy the list of one of `places` to write it.
fn writes(s: &Stmt, lists: &Lists, places: &[bool]) -> bool {
    let place = written(s).and_then(|(slot, _)| lists.place_of(slot));
    place.is_some_and(|p| places[p])
}

/// The local in memory whose list statement `i` releases for the next to replace it by a list
/// that something else holds: a reference to it was taken in the same block.
fn replaced(stmts: &[Stmt], i: usize) -> Option<Local> {
    let (Stmt::Drop(p), Stmt::Assign(d, Rvalue::Use(Operand::Local(new)))) =
        (&stmts[i], stmts.get(i + 1)?)
    else {
        return None;
    };
    let taken = |l: Local| stmts.contains(&Stmt::Dup(l));
    let copied = (stmts[..i].iter().rev()).find_map(|s| match s {
        Stmt::Assign(d, r) if d == new => Some(r),
        _ => None,
    });
    let held = taken(*new)
        || stmts.get(i + 2) == Some(&Stmt::Dup(*p))
        || matches!(copied, Some(Rvalue::Use(Operand::Local(from))) if taken(*from));
    (p == d && held).then_some(*p)
}

/// The blocks that a path of at least one step from block `b` reaches.
fn reached(f: &Function, b: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![b];
    while let Some(at) = todo.pop() {
        for s in f.blocks[at].term.successors() {
            if seen.insert(s.0 as usize) {
                todo.push(s.0 as usize);
            }
        }
    }
    seen
}

#[cfg(test)]
mod tests;
