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
//! only when nothing that runs later reads what the first computed, the next turn of a loop
//! around the two included. The second, or the code between the two, goes without a check only
//! when the first is sure to end without a panic, since the proof that dropped the check may rest
//! on that. Each loop's own
//! locals stay its own, the list is made again each time the two run, and the code between the
//! loops, which now runs before the first, neither panics nor reads what the first computes.
//!
//! The code is the same code, so each panic is reported where it was (program.panic-report),
//! and allocation, which fusion makes less of, is no part of what a program does
//! (builds.same-meaning).

mod chain;
mod rewrite;
mod sites;
mod stage;
#[cfg(test)]
mod tests;

use std::collections::BTreeSet;

use crate::mir::{Function, Local, Operand, Runtime, Stmt};
use crate::opt::fuse::chain::{Made, Pair};
use crate::opt::fuse::sites::Sites;
use crate::opt::fuse::stage::{Kind, Stage};
use crate::opt::loops::{Dominators, Loop, natural_loops};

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
    let nested = |l: &Loop| {
        loops
            .iter()
            .any(|m| m.header != l.header && inside(l, m.header))
    };
    let shared = producer.blocks.iter().any(|&b| inside(consumer, b));
    if nested(producer)
        || nested(consumer)
        || shared
        || !made_each_time(loops, p)
        || p.reads.iter().any(|&(_, w)| w >= p.words.len() as u64)
    {
        return false;
    }
    let mut first = Stage::of(f, &producer.blocks, &|b, i| {
        (b, i) != p.append && (b, i) != p.slot
    });
    first.reads.extend(p.words.iter().filter_map(|w| match w {
        Operand::Local(l) => Some(*l),
        Operand::Const(_) => None,
    }));
    let body: Vec<usize> = (consumer.blocks.iter().copied())
        .filter(|&b| b != consumer.header && b != consumer.latches[0])
        .collect();
    let mut second = Stage::of(f, &body, &|b, i| b != p.body || i >= p.skip);
    second.writes.extend(p.reads.iter().map(|&(e, _)| e));
    let setup = Stage::of(f, &p.setup, &|b, i| !p.removed.contains(&(b, i)));
    let apart = |a: &BTreeSet<Local>, b: &BTreeSet<Local>| a.is_disjoint(b);
    in_either_order(f, sites, p, &body, (&first, &second), setup.trusts)
        && setup.kind == Kind::Pure
        && apart(&first.writes, &second.reads)
        && apart(&second.writes, &first.reads)
        && apart(&first.writes, &second.writes)
        && apart(&setup.reads, &first.writes)
        && apart(&setup.writes, &first.reads)
        && apart(&setup.writes, &first.writes)
}

/// Whether the pair's list is new each time its loops run. A loop around them that doesn't make
/// the list too appends, at each turn, to what the turn before left in it.
fn made_each_time(loops: &[Loop], p: &Pair<'_>) -> bool {
    let (Made::Call(made) | Made::Stmt(made, _)) = p.fresh.0;
    let around = |l: &&Loop| l.header != p.producer.header && inside(l, p.producer.header);
    (loops.iter().filter(around)).all(|l| inside(l, made) && inside(l, p.fresh.1.0))
}

/// Whether running the consumer's code, whose blocks but its header and latch are `body`, by
/// turns with the producer's shows nothing, from what the two can do, `first` the producer's and
/// `second` the consumer's, and from whether the setup trusts a proof.
fn in_either_order(
    f: &Function,
    sites: &Sites,
    p: &Pair<'_>,
    body: &[usize],
    (first, second): (&Stage, &Stage),
    setup_trusts: bool,
) -> bool {
    let (producer, consumer) = (p.producer, p.consumer);
    let exits: Vec<usize> = (body.iter())
        .flat_map(|&b| f.blocks[b].term.successors())
        .map(|s| s.0 as usize)
        .filter(|&s| !inside(consumer, s))
        .collect();
    let early = second.leaves || !exits.is_empty();
    // Where the consumer leaves early, the producer has run in part, so nothing may read what it
    // computed: neither the code after the loops nor the next turn of a loop around them.
    let unseen = |l: &Local| {
        sites.reads[l.0 as usize]
            .iter()
            .all(|&(b, _)| inside(producer, b))
            && !exits.iter().any(|&e| sites.live_at(f, *l, e))
    };
    let orders = match (first.kind, second.kind) {
        (Kind::Unknown, _) | (_, Kind::Unknown) | (Kind::Fails, Kind::Fails) => false,
        (Kind::Pure, _) => !first.leaves || second.kind == Kind::Pure,
        (Kind::Fails, Kind::Pure) => !early,
    };
    // A consumer that can panic or stop early would end a program whose producer runs forever.
    // One that goes without a check, or a setup that does, has a proof that may rest on the
    // producer's having ended without a panic, which holds from the start only if it's sure to.
    // A branch that a proof decided (`opt::discharge`) is a jump with no such mark, and needs none.
    // It goes where the test would have, once the producer has ended. Where the producer never
    // ends, or panics, the consumer is pure and never stops early, so nothing shows its way.
    let ends = chain::ends(f, sites, producer);
    orders
        && (ends || (second.kind == Kind::Pure && !early))
        && (!(second.trusts || setup_trusts) || (ends && first.kind == Kind::Pure))
        && (!early || first.writes.iter().all(unseen))
}

/// Whether the loop `l` holds the block `b`.
fn inside(l: &Loop, b: usize) -> bool {
    l.blocks.binary_search(&b).is_ok()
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
