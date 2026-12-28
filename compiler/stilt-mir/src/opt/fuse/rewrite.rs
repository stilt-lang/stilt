//! Fusing a pair of loops: the setup runs before the producer instead of after it, and where the
//! producer appended an element, the consumer's body runs on it, then the producer's iteration
//! goes on where the consumer's would have stepped. The producer leaves to where the consumer
//! would have, and the list, its moves and the consumer's counter are gone.

use std::collections::BTreeSet;

use crate::mir::{Block, BlockId, Function, Operand, Rvalue, Stmt, Terminator};
use crate::opt::fuse::chain::{Made, Pair};
use crate::prune::retarget;

/// Fuses the pair's loops in `f`. The consumer's header, first block and latch are left for no
/// block to reach.
pub(super) fn rewrite(f: &mut Function, p: &Pair<'_>) {
    let header = p.producer.header;
    let (inner, latch) = (p.consumer.header, p.consumer.latches[0]);
    let entry = p.producer.preheader.expect("a producer has a preheader");
    let (exit, last) = (p.setup[0], *p.setup.last().expect("a setup has a block"));
    let mut gone: BTreeSet<(usize, usize)> = p.removed.iter().copied().collect();
    gone.insert(p.fresh.1);
    if p.slot.0 != p.append.0 {
        gone.insert(p.slot);
    }
    match p.fresh.0 {
        Made::Call(b) => {
            if let Terminator::Call { next, .. } = f.blocks[b].term {
                f.blocks[b].term = Terminator::Goto(next);
            }
        }
        Made::Stmt(b, i) => {
            gone.insert((b, i));
        }
    }
    for (b, block) in f.blocks.iter_mut().enumerate() {
        if gone.iter().any(|&(g, _)| g == b) && b != p.append.0 {
            let mut i = 0;
            block.stmts.retain(|_| {
                i += 1;
                !gone.contains(&(b, i - 1))
            });
        }
    }
    let rest = id(f.blocks.len());
    let left = id(f.blocks.len() + 1);
    let resumed = splice(f, p);
    f.blocks.push(resumed);
    f.blocks.push(Block {
        stmts: Vec::new(),
        term: Terminator::Goto(id(p.exit)),
    });
    let steps = |b: BlockId| if b == id(latch) { rest } else { b };
    for &b in p.consumer.blocks.iter().chain([&p.append.0]) {
        if b != inner && b != latch {
            retarget(&mut f.blocks[b].term, steps);
        }
    }
    let leaves = |b: BlockId| if b == id(exit) { left } else { b };
    for &b in p.producer.blocks.iter().chain([&(rest.0 as usize)]) {
        if b != p.append.0 {
            retarget(&mut f.blocks[b].term, leaves);
        }
    }
    f.blocks[entry].term = Terminator::Goto(id(exit));
    f.blocks[last].term = Terminator::Goto(id(header));
    for &(e, _) in &p.reads {
        f.locals[e.0 as usize].borrowed = false;
    }
}

/// Splits the producer's block at its append: the block runs what came before the append, then
/// the consumer's body on the words appended, and the block it gives runs what came after.
fn splice(f: &mut Function, p: &Pair<'_>) -> Block {
    let (b, k) = p.append;
    let slot = (p.slot.0 == b).then_some(p.slot.1);
    let block = std::mem::replace(
        &mut f.blocks[b],
        Block {
            stmts: Vec::new(),
            term: Terminator::Unreachable,
        },
    );
    let kept = |i: &usize| Some(*i) != slot;
    let mut before: Vec<Stmt> = (0..k)
        .filter(kept)
        .map(|i| block.stmts[i].clone())
        .collect();
    let at = before
        .iter()
        .rev()
        .find(|s| matches!(s, Stmt::At(_)))
        .cloned();
    let after = at.into_iter().chain(
        (k + 1..block.stmts.len())
            .filter(kept)
            .map(|i| block.stmts[i].clone()),
    );
    let resumed = Block {
        stmts: after.collect(),
        term: block.term,
    };
    // A word appended that the consumer doesn't read is released where the producer's code
    // last reads it, as reference counting, which comes after, finds.
    for &(e, w) in &p.reads {
        let word = usize::try_from(w).map_or(Operand::word(0), |w| p.words[w].clone());
        before.push(Stmt::Assign(e, Rvalue::Use(word)));
    }
    let body = &f.blocks[p.body];
    before.extend(body.stmts[p.skip..].iter().cloned());
    f.blocks[b] = Block {
        stmts: before,
        term: body.term.clone(),
    };
    resumed
}

fn id(b: usize) -> BlockId {
    BlockId(u32::try_from(b).expect("under 4G blocks"))
}
