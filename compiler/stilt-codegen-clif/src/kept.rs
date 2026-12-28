//! Closures that keep the code they were made with, in the image of a REPL session
//! (repl.program-edits). A closure's object holds copies of the variables that the version of its
//! code that made it captures, so a later version, which may capture others, can't read it. A
//! changed closure therefore gets a slot of its own: the closures made before reach the code they
//! were made with through the slot they hold, and the code that makes the closure is compiled
//! again, so that those it makes from then on reach the new code.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use stilt_mir::mir::Function;
use stilt_mir::{FnRef, Guard, referenced};

use crate::module::Registry;

/// The functions of `loaded` that make a closure whose code is among `changed`, which must be
/// compiled again beside these. The slots of those closures are forgotten in `reg`, and those of
/// each closure that makes one of them, whose code holds the code of the closure it makes.
pub(crate) fn makers(
    reg: &mut Registry,
    loaded: &HashMap<FnRef, (Arc<Function>, Option<Guard>)>,
    changed: &[Arc<Function>],
) -> Vec<Arc<Function>> {
    let is_closure = |f: &FnRef| matches!(f, FnRef::Closure(..));
    let mut renewed: HashSet<FnRef> = (changed.iter())
        .map(|f| &f.name)
        .filter(|&f| is_closure(f) && loaded.contains_key(f))
        .cloned()
        .collect();
    let mut makers = Vec::new();
    if renewed.is_empty() {
        return makers;
    }
    let given: HashSet<&FnRef> = changed.iter().map(|f| &f.name).collect();
    let mut others: Vec<(&Arc<Function>, Vec<FnRef>)> = (loaded.iter())
        .filter(|(name, _)| !given.contains(name))
        .map(|(_, (f, _))| (f, referenced(f)))
        .collect();
    loop {
        let (made, rest): (Vec<_>, Vec<_>) =
            (others.into_iter()).partition(|(_, named)| named.iter().any(|g| renewed.contains(g)));
        if made.is_empty() {
            break;
        }
        for (f, _) in made {
            if is_closure(&f.name) {
                renewed.insert(f.name.clone());
            }
            makers.push(Arc::clone(f));
        }
        others = rest;
    }
    reg.forget(&renewed);
    makers
}

#[cfg(test)]
mod tests;
