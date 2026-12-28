//! Where each local of a function is defined and read, by block and statement.

use crate::mir::{Function, Local, Operand, Rvalue, Stmt, Terminator, value_in_memory};

/// A place in a function: a block, and a statement's index in it, or `None` for its terminator.
pub(super) type Site = (usize, Option<usize>);

/// Each local's definitions and reads. A pointer to one word of a value in memory reaches each of
/// its words, so taking it counts as a read of them all.
pub(super) struct Sites {
    pub(super) defs: Vec<Vec<Site>>,
    pub(super) reads: Vec<Vec<Site>>,
}

impl Sites {
    pub(super) fn of(f: &Function) -> Self {
        let mut s = Sites {
            defs: vec![Vec::new(); f.locals.len()],
            reads: vec![Vec::new(); f.locals.len()],
        };
        for p in &f.params {
            s.defs[p.local.0 as usize].push((usize::MAX, None));
        }
        for (b, block) in f.blocks.iter().enumerate() {
            for (i, stmt) in block.stmts.iter().enumerate() {
                s.stmt(f, stmt, (b, Some(i)));
            }
            s.term(&block.term, (b, None));
        }
        s
    }

    fn read(&mut self, o: &Operand, at: Site) {
        if let Operand::Local(l) = o {
            self.reads[l.0 as usize].push(at);
        }
    }

    fn stmt(&mut self, f: &Function, stmt: &Stmt, at: Site) {
        match stmt {
            Stmt::Assign(d, r) => {
                self.defs[d.0 as usize].push(at);
                if let Rvalue::SlotOf(l) = r {
                    value_in_memory(f, *l).for_each(|word| self.reads[word].push(at));
                }
                r.operands().into_iter().for_each(|o| self.read(o, at));
            }
            Stmt::Effect(_, args) => args.iter().for_each(|o| self.read(o, at)),
            Stmt::Store { slot, value, .. } => {
                self.read(slot, at);
                self.read(value, at);
            }
            Stmt::Dup(l) | Stmt::Drop(l) => self.reads[l.0 as usize].push(at),
            Stmt::ReleaseConstants | Stmt::At(_) | Stmt::Count(..) => {}
        }
    }

    fn term(&mut self, t: &Terminator, at: Site) {
        t.operands().into_iter().for_each(|o| self.read(o, at));
        if let Terminator::Call { dest, raised, .. } = t {
            for d in dest.iter().chain(raised.iter().flat_map(|(e, _)| e)) {
                self.defs[d.0 as usize].push(at);
            }
        }
    }

    /// The one definition of `l`, if it has exactly one.
    pub(super) fn only_def(&self, l: Local) -> Option<Site> {
        match self.defs[l.0 as usize].as_slice() {
            [one] => Some(*one),
            _ => None,
        }
    }

    /// The one read of `l`, if it has exactly one.
    pub(super) fn only_read(&self, l: Local) -> Option<Site> {
        match self.reads[l.0 as usize].as_slice() {
            [one] => Some(*one),
            _ => None,
        }
    }

    /// Whether what `l` holds where the block `from` starts can be read from there on, before
    /// anything else is stored in it, on some path. A terminator's store isn't counted, since it
    /// may store on one of its edges alone.
    pub(super) fn live_at(&self, f: &Function, l: Local, from: usize) -> bool {
        let first = |sites: &[Site], b: usize| {
            let places = sites.iter().filter(|s| s.0 == b).map(|s| s.1);
            places.min_by_key(|i| i.unwrap_or(usize::MAX))
        };
        let (reads, defs) = (&self.reads[l.0 as usize], &self.defs[l.0 as usize]);
        let mut seen = vec![false; f.blocks.len()];
        let mut stack = vec![from];
        while let Some(b) = stack.pop() {
            if std::mem::replace(&mut seen[b], true) {
                continue;
            }
            let stored = first(defs, b).flatten();
            match first(reads, b) {
                Some(read) if stored.is_none_or(|d| read.is_some_and(|r| r <= d)) => return true,
                _ if stored.is_some() => {}
                _ => stack.extend(f.blocks[b].term.successors().iter().map(|s| s.0 as usize)),
            }
        }
        false
    }
}

/// The statement at a site of a statement.
pub(super) fn stmt_at(f: &Function, (b, i): Site) -> Option<&Stmt> {
    f.blocks.get(b)?.stmts.get(i?)
}
