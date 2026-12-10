//! Fusing loops, for release builds (builds.fusion): a chain of list operations, such as
//! `xs.map(f).filter(g).fold(0, h)`, runs as one loop that makes no list between its steps,
//! where that changes nothing that the program does.
//!
//! Fusion reads a function after inlining ([`crate::opt::inline`]), where each operation of the
//! standard library is the loop of its body and each closure it calls is that loop's code, so
//! that a chain is loops one after the other, each reading the list that the one before
//! appended to ([`chain`]). Fusing two of them runs the second's code on each element where the
//! first appended it ([`rewrite`]). That reorders their code: the first's code on every element
//! ran before any of the second's, and now they take turns. A program observes the order only
//! through what the code does ([`stage`]): so the two fuse when neither can do anything but
//! panic, and at most one of them can panic. Then the one that can panic meets the same
//! elements in the same order, and panics on the same one, while the other's work, which
//! nothing observes, runs on fewer elements or more. The second may stop early, as `any` does,
//! only when the first can't panic, since stopping early would skip the first's panic, and
//! only when nothing after the loops reads what the first computed. Each loop's own locals stay
//! its own, and the code between the loops, which now runs before the first, neither panics nor
//! reads what the first computes.
//!
//! The code is the same code, so each panic is reported where it was (program.panic-report),
//! and allocation, which fusion makes less of, is no part of what a program does
//! (builds.same-meaning).

mod chain;
mod rewrite;
mod sites;
mod stage;

use std::collections::BTreeSet;

use crate::mir::{Function, Local, Runtime, Stmt};
use crate::opt::fuse::chain::Pair;
use crate::opt::fuse::sites::Sites;
use crate::opt::fuse::stage::{Kind, Stage};
use crate::opt::loops::{Dominators, Loop, natural_loops};

const RELAXED: bool = true;

/// The most loops that fusion removes from one function, which bounds its work.
const MOST: usize = 64;

/// The loops of a function that run as one: for each loop that fusion made, the location word
/// of each loop it was made of, in their order in the source, as [`Stmt::At`] marks them.
pub type Fused = Vec<Vec<u64>>;

/// `f` with its chains of loops fused, and the loops it fused, if it fused any.
///
/// # Panics
///
/// Never: the header of each loop it fused is one that its rewrite leaves reachable.
#[must_use]
pub fn fuse(f: &Function) -> Option<(Function, Fused)> {
    let appends = (f.blocks.iter().flat_map(|b| &b.stmts))
        .any(|s| matches!(s, Stmt::Effect(Runtime::ListAppend, _)));
    if f.broken || !appends {
        return None;
    }
    let mut g = f.clone();
    // The checks that the facts prove can't fail are no panics that order could change.
    if crate::opt::discharge(&mut g) {
        crate::prune::keep_reachable(&mut g);
    }
    let mut groups: Vec<(usize, Vec<u64>)> = Vec::new();
    for _ in 0..MOST {
        let Some((producer, consumer)) = fuse_one(&mut g) else {
            break;
        };
        let mut words = take(&mut groups, producer.0).unwrap_or_else(|| vec![producer.1]);
        words.extend(take(&mut groups, consumer.0).unwrap_or_else(|| vec![consumer.1]));
        groups.push((producer.0, words));
        let renumbered = reachable(&g);
        crate::prune::keep_reachable(&mut g);
        for (header, _) in &mut groups {
            *header = renumbered[*header].expect("a fused loop's header is reached");
        }
    }
    (!groups.is_empty()).then(|| (g, groups.into_iter().map(|(_, w)| w).collect()))
}

/// The words of the group whose loop has its header at `header`, taken out of `groups`.
fn take(groups: &mut Vec<(usize, Vec<u64>)>, header: usize) -> Option<Vec<u64>> {
    let i = groups.iter().position(|(h, _)| *h == header)?;
    Some(groups.remove(i).1)
}

/// Fuses one pair of loops of `f`, if one can fuse, and gives the producer's header and
/// location word, and the consumer's.
fn fuse_one(f: &mut Function) -> Option<((usize, u64), (usize, u64))> {
    let dom = Dominators::of(f);
    let loops = natural_loops(f, &dom);
    let sites = Sites::of(f);
    let pair = loops
        .iter()
        .find_map(|c| chain::pair(f, &sites, &loops, c).filter(|p| legal(f, &loops, &sites, p)))?;
    let producer = (pair.producer.header, location(f, pair.producer.header));
    let consumer = (pair.consumer.header, location(f, pair.consumer.header));
    rewrite::rewrite(f, &pair);
    Some((producer, consumer))
}

/// The location word of a loop's header: the last that marks its code.
fn location(f: &Function, header: usize) -> u64 {
    (f.blocks[header].stmts.iter())
        .rev()
        .find_map(|s| match s {
            Stmt::At(w) | Stmt::Count(_, w) => Some(*w),
            _ => None,
        })
        .unwrap_or(0)
}

/// Whether fusing the pair changes nothing that the program does.
fn legal(f: &Function, loops: &[Loop], sites: &Sites, p: &Pair<'_>) -> bool {
    let (producer, consumer) = (p.producer, p.consumer);
    let inside = |l: &Loop, b: usize| l.blocks.binary_search(&b).is_ok();
    let nested = |l: &Loop| {
        loops
            .iter()
            .any(|m| m.header != l.header && inside(l, m.header))
    };
    let shared = producer.blocks.iter().any(|&b| inside(consumer, b));
    if nested(producer)
        || nested(consumer)
        || shared
        || p.reads.iter().any(|&(_, w)| w >= p.words.len() as u64)
    {
        return false;
    }
    let first = Stage::of(f, &producer.blocks, &|b, i| {
        (b, i) != p.append && (b, i) != p.slot
    });
    let body: Vec<usize> = (consumer.blocks.iter().copied())
        .filter(|&b| b != consumer.header && b != consumer.latches[0])
        .collect();
    let mut second = Stage::of(f, &body, &|b, i| b != p.body || i >= p.skip);
    second.writes.extend(p.reads.iter().map(|&(e, _)| e));
    let setup = Stage::of(f, &p.setup, &|b, i| !p.removed.contains(&(b, i)));
    let early = second.leaves
        || (body.iter())
            .flat_map(|&b| f.blocks[b].term.successors())
            .any(|s| !inside(consumer, s.0 as usize));
    let kept = |l: &Local| {
        sites.reads[l.0 as usize]
            .iter()
            .all(|&(b, _)| inside(producer, b))
    };
    let orders = match (first.kind, second.kind) {
        (Kind::Unknown, _) | (_, Kind::Unknown) | (Kind::Fails, Kind::Fails) => false,
        (Kind::Fails, _) | (_, Kind::Fails) if !RELAXED => false,
        (Kind::Pure, _) => !first.leaves || second.kind == Kind::Pure,
        (Kind::Fails, Kind::Pure) => !early,
    };
    let early_unseen = !early || first.writes.iter().all(kept);
    // A consumer that can panic or stop early would end a program whose producer runs forever.
    let ends = (second.kind == Kind::Pure && !early) || chain::ends(f, sites, producer);
    let apart = |a: &BTreeSet<Local>, b: &BTreeSet<Local>| a.is_disjoint(b);
    orders
        && ends
        && early_unseen
        && setup.kind == Kind::Pure
        && apart(&first.writes, &second.reads)
        && apart(&second.writes, &first.reads)
        && apart(&first.writes, &second.writes)
        && apart(&setup.reads, &first.writes)
        && apart(&setup.writes, &first.reads)
        && apart(&setup.writes, &first.writes)
}

/// The number each block that the entry reaches has once the others are removed, as
/// [`crate::prune::keep_reachable`] numbers them.
fn reachable(f: &Function) -> Vec<Option<usize>> {
    let mut seen = vec![false; f.blocks.len()];
    let mut stack = vec![0];
    while let Some(b) = stack.pop() {
        if !std::mem::replace(&mut seen[b], true) {
            stack.extend(f.blocks[b].term.successors().iter().map(|s| s.0 as usize));
        }
    }
    let mut next = 0;
    seen.iter()
        .map(|&kept| {
            kept.then(|| {
                next += 1;
                next - 1
            })
        })
        .collect()
}
