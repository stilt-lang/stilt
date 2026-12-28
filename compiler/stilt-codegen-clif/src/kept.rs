//! Closures that keep the code they were made with. A closure's object holds copies of the
//! variables that the version of its code that made it captures, so a later version that relies
//! on other captures can't read it ([`Function::object`]). A changed closure then gets a slot of
//! its own: the closures made before reach the code they were made with through the slot they
//! hold, and the code that makes the closure is compiled again, so that those it makes from then
//! on reach the new code.
//!
//! In the image of a running program, a closure that relies on what it relied on before takes its
//! new code in its place, as any function does (run.closures-across-edits). In a REPL session's,
//! every changed closure keeps its code (repl.program-edits).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use stilt_mir::mir::Function;
use stilt_mir::{FnRef, Guard, referenced};

use crate::module::Registry;

/// The functions of `loaded` that make a closure that keeps its code, though its code is among
/// `changed`: they must be compiled again beside these. Every changed closure does when `every`
/// is set, and otherwise one that relies on something else than before. The slots of those
/// closures are forgotten in `reg`, and when `every` is set, those of each closure that makes one
/// of them, whose code holds the code of the closure it makes.
pub(crate) fn makers(
    reg: &mut Registry,
    loaded: &HashMap<FnRef, (Arc<Function>, Option<Guard>)>,
    changed: &[Arc<Function>],
    every: bool,
) -> Vec<Arc<Function>> {
    let is_closure = |f: &FnRef| matches!(f, FnRef::Closure(..));
    let keeps = |now: &Function| {
        let before = loaded.get(&now.name);
        before.is_some_and(|(f, _)| every || f.object.is_none() || f.object != now.object)
    };
    let mut renewed: HashSet<FnRef> = (changed.iter())
        .filter(|f| is_closure(&f.name) && keeps(f))
        .map(|f| f.name.clone())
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
            if every && is_closure(&f.name) {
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
