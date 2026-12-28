//! Finding two loops to fuse: a **producer**, a loop that appends to a fresh list, and a
//! **consumer**, the next loop, which reads that list's elements once each, in order, as the
//! lowering of `for x in xs` reads them, while nothing else reads the list. Between them, the
//! list moves into the consumer, and code that sets up the consumer runs: the **setup**.

use crate::mir::{
    Callee, Const, Function, Local, NumKind, Operand, Prim, Runtime, Rvalue, Stmt, Terminator,
};
use crate::opt::fuse::sites::{Site, Sites, stmt_at};
use crate::opt::fuse::stage::is_list_new;
use crate::opt::loops::{Loop, predecessors};

/// The most blocks of setup between two loops that fuse.
const SETUP: usize = 64;

/// Two loops that fuse, and what of them the fusion removes or rewrites.
pub(super) struct Pair<'l> {
    pub(super) producer: &'l Loop,
    pub(super) consumer: &'l Loop,
    /// The producer's exit, then each block of the setup, the last of which enters the consumer.
    pub(super) setup: Vec<usize>,
    /// The statement that appends to the list, and the words it appends.
    pub(super) append: (usize, usize),
    pub(super) words: Vec<Operand>,
    /// The statement that takes the pointer to the list that the append writes through.
    pub(super) slot: (usize, usize),
    /// The consumer's first block, the locals its reads of an element give with the word each
    /// reads, and how many of its statements, the reads among them, come before the rest.
    pub(super) body: usize,
    pub(super) reads: Vec<(Local, u64)>,
    pub(super) skip: usize,
    /// The block the consumer leaves to when it has read every element.
    pub(super) exit: usize,
    /// The setup's statements that only move the list or set up the reading of it.
    pub(super) removed: Vec<(usize, usize)>,
    /// What makes the list, and the statement that binds it.
    pub(super) fresh: (Made, (usize, usize)),
}

/// What makes a fresh list: the call of `List.new` that ends a block, or a statement of the
/// runtime's, as a literal `[]` is lowered.
#[derive(Clone, Copy)]
pub(super) enum Made {
    Call(usize),
    Stmt(usize, usize),
}

/// How the consumer reads its list: the list, the counter, the length, and its first block.
struct Reading {
    list: Local,
    counter: Local,
    len: Local,
    body: usize,
    exit: usize,
    reads: Vec<(Local, u64)>,
    shape: Operand,
    skip: usize,
}

/// The pair whose consumer is `consumer`, if it has the form of one.
pub(super) fn pair<'l>(
    f: &Function,
    sites: &Sites,
    loops: &'l [Loop],
    consumer: &'l Loop,
) -> Option<Pair<'l>> {
    let reading = reading(f, sites, consumer)?;
    let (list, moved) = appended_to(f, sites, reading.list)?;
    let (slot, append, words) = appended(f, sites, list, &reading.shape)?;
    let producer = loops
        .iter()
        .find(|l| l.blocks.binary_search(&append.0).is_ok())?;
    let setup = setup(f, producer, consumer)?;
    let in_setup = |at: Site| at.1.is_some() && setup.contains(&at.0);
    let mut removed = Vec::new();
    for l in &moved {
        removed.push(sites.only_def(*l)?);
    }
    // A list moved out may be zeroed where it moves, which goes with it.
    let zeroed = (sites.defs[list.0 as usize].iter()).copied().find(|&at| {
        matches!(
            stmt_at(f, at),
            Some(Stmt::Assign(_, Rvalue::Use(Operand::Const(Const::Word(0)))))
        )
    });
    removed.extend(zeroed);
    removed.push(measured(f, sites, &reading)?);
    let start = (sites.defs[reading.counter.0 as usize].iter())
        .copied()
        .find(|at| !consumer.blocks.contains(&at.0))?;
    removed.push(start);
    let fresh = made_by_new(f, sites, list)?;
    let bound = (fresh.1.0, Some(fresh.1.1));
    let defs = &sites.defs[list.0 as usize];
    let fresh_list = defs.len() == 1 + usize::from(zeroed.is_some())
        && defs.contains(&bound)
        && producer.blocks.binary_search(&bound.0).is_err()
        && !setup.contains(&bound.0);
    let preds = predecessors(f);
    let drops = drops(f, sites, &reading);
    if !removed.iter().all(|&at| in_setup(at))
        || !counter_alone(f, sites, &reading, consumer, (start, drops.len()))
        || !fresh_list
        || preds[reading.body] != [consumer.header]
    {
        return None;
    }
    removed.extend(drops.into_iter().map(|(b, i)| (b, Some(i))));
    Some(Pair {
        producer,
        consumer,
        setup,
        append,
        words,
        slot,
        body: reading.body,
        reads: reading.reads,
        skip: reading.skip,
        exit: reading.exit,
        removed: removed
            .into_iter()
            .map(|(b, i)| (b, i.expect("a statement")))
            .collect(),
        fresh,
    })
}

/// The statement that gives the consumer's bound, if that is the length of the list it reads. A
/// loop over two lists at once, as `for (x, y) in xs.zip(ys)`, stops at the end of the shorter, so
/// it may leave elements that the fused loop would read.
fn measured(f: &Function, sites: &Sites, r: &Reading) -> Option<Site> {
    let at = sites.only_def(r.len)?;
    let length = matches!(
        stmt_at(f, at),
        Some(Stmt::Assign(_, Rvalue::Runtime(Runtime::ListLen, args)))
            if args[..] == [Operand::Local(r.list)]
    );
    length.then_some(at)
}

/// A counted loop's counter, bound, first block and exit.
struct Counting {
    counter: Local,
    len: Local,
    body: usize,
    exit: usize,
}

/// Whether the loop `l` ends: it is counted, and in it only its step writes its counter and
/// nothing writes its bound, neither of which a pointer reaches. It has no inner loop, since fusion takes none, so it runs its body
/// at most as many times as its bound says, and each run ends unless it calls a function, which
/// makes it no stage that fuses ([`super::stage`]).
pub(super) fn ends(f: &Function, sites: &Sites, l: &Loop) -> bool {
    let inside = |&(b, _): &Site| l.blocks.binary_search(&b).is_ok();
    counting(f, sites, l).is_some_and(|c| {
        let steps = sites.defs[c.counter.0 as usize]
            .iter()
            .filter(|at| inside(at));
        steps.map(|&(b, _)| b).eq([l.latches[0]])
            && !sites.defs[c.len.0 as usize].iter().any(inside)
            && [c.counter, c.len]
                .iter()
                .all(|c| !f.locals[c.0 as usize].slot)
    })
}

/// How a loop counts, if its header tests its counter against a bound, for its branch alone, and
/// its one latch steps the counter by one, as the lowering of `for` over a range or a list does.
fn counting(f: &Function, sites: &Sites, l: &Loop) -> Option<Counting> {
    let [latch] = l.latches[..] else { return None };
    let header = &f.blocks[l.header];
    let [Stmt::Assign(test, Rvalue::Prim(Prim::Lt(NumKind::I64), args, _))] =
        &code(&header.stmts)[..]
    else {
        return None;
    };
    let [Operand::Local(counter), Operand::Local(len)] = args[..] else {
        return None;
    };
    let Terminator::Branch {
        cond: Operand::Local(c),
        then,
        otherwise,
    } = header.term
    else {
        return None;
    };
    let (body, exit) = (then.0 as usize, otherwise.0 as usize);
    if c != *test
        || sites.only_read(c) != Some((l.header, None))
        || body == l.header
        || l.blocks.binary_search(&body).is_err()
        || l.blocks.binary_search(&exit).is_ok()
    {
        return None;
    }
    let step = &f.blocks[latch];
    let [Stmt::Assign(d, Rvalue::Prim(Prim::AddWrap(NumKind::I64), step_args, _))] =
        &code(&step.stmts)[..]
    else {
        return None;
    };
    let one = [Operand::Local(counter), Operand::word(1)];
    let back = Terminator::Goto(crate::mir::BlockId(u32::try_from(l.header).ok()?));
    if *d != counter || step_args[..] != one || step.term != back {
        return None;
    }
    Some(Counting {
        counter,
        len,
        body,
        exit,
    })
}

/// The list that the producer appends to, which moves into `read`, the list the consumer reads,
/// and the locals it moves through on the way, `read` first. Its two reads are the pointer that
/// the append takes and that move: any other, as `out[0]` after the loops or a second append,
/// would read a list that the fused loop doesn't make.
fn appended_to(f: &Function, sites: &Sites, read: Local) -> Option<(Local, Vec<Local>)> {
    let mut moved = vec![read];
    loop {
        let at = sites.only_def(*moved.last()?)?;
        let Some(Stmt::Assign(_, Rvalue::Use(Operand::Local(from)))) = stmt_at(f, at) else {
            return None;
        };
        let pointed =
            |at: &Site| matches!(stmt_at(f, *at), Some(Stmt::Assign(_, Rvalue::SlotOf(_))));
        let reads = &sites.reads[from.0 as usize];
        if reads.iter().any(pointed) {
            return (reads.len() == 2).then_some((*from, moved));
        }
        sites.only_read(*from)?;
        moved.push(*from);
        if moved.len() > 8 {
            return None;
        }
    }
}

/// How a loop reads a list, if it is a loop of `for x in xs` over a list `xs`: it is counted
/// against the list's length, and its first block reads the words of the element at the counter,
/// which nothing else reads.
fn reading(f: &Function, sites: &Sites, lp: &Loop) -> Option<Reading> {
    let Counting {
        counter,
        len,
        body,
        exit,
    } = counting(f, sites, lp)?;
    let (mut reads, mut list, mut shape, mut skip) = (Vec::new(), None, None, 0);
    for (position, stmt) in f.blocks[body].stmts.iter().enumerate() {
        match stmt {
            Stmt::At(_) | Stmt::Count(..) => {}
            Stmt::Assign(
                element,
                Rvalue::Runtime(op @ (Runtime::ListAt | Runtime::ListIndex), args),
            ) => {
                // `ListIndex` takes the location first.
                let args = if *op == Runtime::ListIndex {
                    &args[1..]
                } else {
                    &args[..]
                };
                let [
                    Operand::Local(xs),
                    Operand::Local(index),
                    elem,
                    Operand::Const(Const::Word(word)),
                ] = args
                else {
                    break;
                };
                if *index != counter
                    || list.is_some_and(|known| known != *xs)
                    || shape.as_ref().is_some_and(|known| known != elem)
                {
                    break;
                }
                (list, shape) = (Some(*xs), Some(elem.clone()));
                reads.push((*element, *word));
            }
            _ => break,
        }
        skip = position + 1;
    }
    Some(Reading {
        list: list?,
        counter,
        len,
        body,
        exit,
        reads,
        shape: shape?,
        skip,
    })
}

/// The statements that do something, without the markers of locations and counts.
fn code(stmts: &[Stmt]) -> Vec<&Stmt> {
    stmts
        .iter()
        .filter(|s| !matches!(s, Stmt::At(_) | Stmt::Count(..)))
        .collect()
}

/// The statement that takes the pointer to a list, the one that appends through it, and the
/// words appended.
type Appended = ((usize, usize), (usize, usize), Vec<Operand>);

/// The statement that takes the pointer to `list` and the one that appends through it, with
/// the words appended, if those are its one pointer and its one append, of elements of `shape`.
fn appended(f: &Function, sites: &Sites, list: Local, shape: &Operand) -> Option<Appended> {
    let slot = (sites.reads[list.0 as usize].iter()).copied().find(
        |&at| matches!(stmt_at(f, at), Some(Stmt::Assign(_, Rvalue::SlotOf(l))) if *l == list),
    )?;
    let Some(Stmt::Assign(pointer, _)) = stmt_at(f, slot) else {
        return None;
    };
    let append = sites.only_read(*pointer)?;
    let Some(Stmt::Effect(Runtime::ListAppend, args)) = stmt_at(f, append) else {
        return None;
    };
    if args.first() != Some(&Operand::Local(*pointer))
        || args.get(1) != Some(shape)
        || !matches!(shape, Operand::Const(_))
    {
        return None;
    }
    Some(((slot.0, slot.1?), (append.0, append.1?), args[2..].to_vec()))
}

/// The setup between the producer and the consumer: the producer's one exit, which only the
/// producer enters, and the blocks after it, each entered from the one before alone, up to the
/// consumer's preheader.
fn setup(f: &Function, producer: &Loop, consumer: &Loop) -> Option<Vec<usize>> {
    let inside = |l: &Loop, b: usize| l.blocks.binary_search(&b).is_ok();
    producer.preheader?;
    let entry = consumer.preheader?;
    let exits: Vec<usize> = (producer.blocks.iter())
        .flat_map(|&b| f.blocks[b].term.successors())
        .map(|s| s.0 as usize)
        .filter(|&s| !inside(producer, s))
        .collect();
    let exit = *exits.first()?;
    let preds = predecessors(f);
    if exits.iter().any(|&e| e != exit) || !preds[exit].iter().all(|&p| inside(producer, p)) {
        return None;
    }
    let mut setup = vec![exit];
    let mut at = exit;
    while at != entry {
        let next = match &f.blocks[at].term {
            Terminator::Goto(n) => n.0 as usize,
            Terminator::Call {
                callee: Callee::Direct(g),
                raised: None,
                next,
                ..
            } if is_list_new(g) => next.0 as usize,
            _ => return None,
        };
        if preds[next].len() != 1
            || inside(producer, next)
            || inside(consumer, next)
            || setup.len() == SETUP
        {
            return None;
        }
        setup.push(next);
        at = next;
    }
    Some(setup)
}

/// The releases of the consumer's list where the consumer leaves, as a list moved into the
/// loop is released, which go with the list.
fn drops(f: &Function, sites: &Sites, r: &Reading) -> Vec<(usize, usize)> {
    (sites.reads[r.list.0 as usize].iter())
        .filter_map(|&(b, i)| Some((b, i?)))
        .filter(|&(b, i)| {
            b == r.exit && matches!(&f.blocks[b].stmts[i], Stmt::Drop(l) if *l == r.list)
        })
        .collect()
}

/// Whether the consumer's counter and length serve only its reading of the list: the counter
/// starts at 0 in the setup and is read only by the test, the step and the reads, and the
/// length only by the test, while the list is read by its length, the reads and its `drops`
/// releases alone.
fn counter_alone(
    f: &Function,
    sites: &Sites,
    r: &Reading,
    consumer: &Loop,
    (start, drops): (Site, usize),
) -> bool {
    let starts_at_zero = matches!(
        stmt_at(f, start),
        Some(Stmt::Assign(_, Rvalue::Use(Operand::Const(Const::Word(0)))))
    );
    let counter_reads = sites.reads[r.counter.0 as usize].len();
    starts_at_zero
        && sites.defs[r.counter.0 as usize].len() == 2
        && counter_reads == 2 + r.reads.len()
        && sites.reads[r.len.0 as usize]
            == [(consumer.header, Some(code_index(f, consumer.header)))]
        && sites.reads[r.list.0 as usize].len() == 1 + r.reads.len() + drops
}

/// The index of the one statement of a block that isn't a marker.
fn code_index(f: &Function, b: usize) -> usize {
    (f.blocks[b].stmts.iter())
        .position(|s| !matches!(s, Stmt::At(_) | Stmt::Count(..)))
        .unwrap_or(0)
}

/// What makes the new list whose result alone is bound to `list`, and the statement that binds
/// it.
fn made_by_new(f: &Function, sites: &Sites, list: Local) -> Option<(Made, (usize, usize))> {
    sites.defs[list.0 as usize].iter().find_map(|&at| {
        let Some(Stmt::Assign(_, Rvalue::Use(Operand::Local(new)))) = stmt_at(f, at) else {
            return None;
        };
        sites.only_read(*new)?;
        let made = match sites.only_def(*new)? {
            // A parameter has no block that defines it.
            (call, None) => {
                let Terminator::Call {
                    callee: Callee::Direct(g),
                    dest,
                    raised: None,
                    ..
                } = &f.blocks.get(call)?.term
                else {
                    return None;
                };
                (is_list_new(g) && dest[..] == [*new]).then_some(Made::Call(call))?
            }
            (b, Some(i)) => {
                let Some(Stmt::Assign(_, Rvalue::Runtime(Runtime::ListNew, _))) =
                    stmt_at(f, (b, Some(i)))
                else {
                    return None;
                };
                Made::Stmt(b, i)
            }
        };
        Some((made, (at.0, at.1?)))
    })
}
