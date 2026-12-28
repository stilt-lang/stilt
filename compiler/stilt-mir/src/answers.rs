//! What the impls of `Hash`, `Eq` and `Ord` that a program writes answer, and which of them an edit
//! made answer otherwise.
//!
//! A map finds a key by the hash that the key had when it was inserted, and by `eq` among the keys
//! of that hash (std.finding-keys), and a heap keeps its elements in the order of `compare`. So
//! what a program or a session holds relies on the answers it was built with, which bodies alone
//! give, unlike what an [`Interface`] tells (repl.bindings-across-edits and run.starting-again).
//!
//! An impl's answers follow the code that its members reach, which the walk of a program finds
//! too: calls, dictionaries, structural impls and constants. Each body reached counts by its typed
//! code and not by its MIR, which holds the lines of its source, so that a comment, or a line added
//! above the impl, changes no answer. The standard library's bodies are the same in every version
//! of a program, and count by their names.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};

use stilt_db::{Db, Program, parallel};
use stilt_hir::hir::Item;
use stilt_hir::values::{ConstValue, Constant, expanded_value};

use crate::interface::Interface;
use crate::items::{Code, FnRef, code_of};
use crate::walk::references;

/// The traits by whose answers a map finds its keys and a heap orders its elements.
const TRAITS: [&str; 3] = ["Eq", "Hash", "Ord"];

/// The impls of `Hash`, `Eq` and `Ord` that a program writes, by the trait, first, and the type
/// constructor, second, each with a hash of the code that its answers follow.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Answers {
    impls: BTreeMap<(Item, Item), u64>,
}

impl Answers {
    /// The impls that answer otherwise in `now` than in this version of the program, which
    /// declares `declared`: those whose code changed, those that are gone, and those that replace a
    /// structural impl (traits.structural-impls). A type that had no impl of the trait was the key
    /// of no map, so its first impl changes no answer.
    #[must_use]
    pub fn changed(&self, now: &Answers, declared: &Interface) -> Vec<(Item, Item)> {
        let before = self.impls.iter();
        let mut changed: Vec<(Item, Item)> = before
            .filter(|(key, code)| now.impls.get(key) != Some(code))
            .map(|(key, _)| key.clone())
            .collect();
        let new = now.impls.keys().filter(|k| !self.impls.contains_key(k));
        changed.extend(declared.structural_among(new));
        changed
    }
}

/// What the program's impls of `Hash`, `Eq` and `Ord` answer. Each member's code is read by a query
/// of its own, across the machine's cores, so that asking again after an edit walks again only from
/// the members that reach what it changed.
#[must_use]
pub fn answers_of<D: Db + Clone>(db: &D, program: Program) -> Answers {
    let written = written(db, program);
    let code = parallel::map_with(db, &written, |db, (_, members)| {
        let mut hasher = DefaultHasher::new();
        for member in members {
            reached_code(db, program, member.clone()).hash(&mut hasher);
        }
        hasher.finish()
    });
    let impls = written.into_iter().map(|(key, _)| key).zip(code);
    Answers {
        impls: impls.collect(),
    }
}

/// The impls of [`TRAITS`] that the program's own modules write, each with its members, in the order
/// of their names.
fn written(db: &dyn Db, program: Program) -> Vec<((Item, Item), Vec<FnRef>)> {
    let modules = stilt_hir::def_map(db, program);
    let traits = TRAITS.map(stilt_hir::decls::prelude_item);
    let impls = &stilt_hir::declarations(db, program).trait_impls;
    impls
        .iter()
        .filter(|((of, _), info)| {
            traits.contains(of) && !modules.module(&info.decl.module).is_some_and(|m| m.std)
        })
        .map(|(key, info)| {
            let mut names: Vec<_> = info.members.iter().map(|m| m.name).collect();
            names.sort_unstable();
            let member = |name| FnRef::ImplMethod(key.0.clone(), key.1.clone(), name);
            (key.clone(), names.into_iter().map(member).collect())
        })
        .collect()
}

/// A hash of the code that `member` reaches: the name of each function and constant that it reaches,
/// itself first, with what each does itself.
// Salsa takes a query's key by value.
#[allow(clippy::needless_pass_by_value)]
#[salsa::tracked(returns(copy))]
fn reached_code(db: &dyn Db, program: Program, member: FnRef) -> u64 {
    let mut hasher = DefaultHasher::new();
    let mut seen = HashSet::from([member.clone()]);
    let mut stack = vec![member];
    while let Some(f) = stack.pop() {
        f.hash(&mut hasher);
        if own_code(db, program, &f, &mut hasher) {
            let named = references(db, program, f);
            let new = named.iter().filter(|g| seen.insert((*g).clone()));
            stack.extend(new.cloned());
        }
    }
    hasher.finish()
}

/// Hashes what `f` does itself, and tells whether what it does follows what it names too. The
/// computed value of a constant is all that reading it gives, however the constant writes it.
fn own_code(db: &dyn Db, program: Program, f: &FnRef, hasher: &mut DefaultHasher) -> bool {
    let constant = match f {
        FnRef::Foreign(_) => return false,
        FnRef::Const(item) => Some(Constant::Global(item.clone())),
        FnRef::MemberConst(owner, name) => Some(Constant::Member(owner.clone(), *name)),
        _ => None,
    };
    if let Some(constant) = constant
        && let ConstValue::Value(ty, value) = expanded_value(db, program, constant)
    {
        (ty, value).hash(hasher);
        return false;
    }
    match code_of(db, program, f.clone()) {
        Some(Code::Native) => false,
        Some(Code::Body(file, index)) => {
            if !program.std(db).contains(&file) {
                stilt_types::code_hash(db, program, file, index).hash(hasher);
            }
            true
        }
        // The compiler makes it, from the types and the impls that its name tells.
        None => true,
    }
}

#[cfg(test)]
mod tests;
