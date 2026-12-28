//! What code compiled before an edit relies on of the program's declarations: what each type,
//! trait, effect, constant, function, member and impl declares, without the bodies.
//!
//! Code reaches a function through its slot, which holds the function's latest code, so code that
//! an edit doesn't compile again calls the new version as it called the old one. That is sound only
//! while the declarations it was compiled against say what they said: the signatures give the
//! arguments and the result of a call, the types and the traits the layouts of values and of
//! dictionaries. The REPL keeps a value that holds code on that condition alone
//! (repl.bindings-across-edits).
//!
//! A declaration says the same wherever it stands in its file, so an [`Interface`] forgets the
//! places of the declarations that its generics name ([`unplaced`]).

mod changes;
mod unplaced;

use std::collections::HashMap;
use std::sync::Arc;

use stilt_db::{Db, Program};
use stilt_hir::decls::{EffectInfo, FnSig, ImplInfo, MemberInfo, TraitInfo, TypeInfo};
use stilt_hir::hir::{Item, Name, Ty};

/// The trait that a member's impl block is of, if it is a trait's, then the type constructor the
/// block is for, and the member's name.
type MemberKey = (Option<Item>, Item, Name);

/// What a program's declarations say, without their bodies and their places.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    types: HashMap<Item, TypeInfo>,
    traits: HashMap<Item, TraitInfo>,
    effects: HashMap<Item, EffectInfo>,
    constants: HashMap<Item, Ty>,
    functions: HashMap<Item, FnSig>,
    /// The members of each name, of which only a program with errors has several.
    members: HashMap<MemberKey, Vec<MemberInfo>>,
    /// The impl of each trait, first, for each type constructor, second, without its members.
    impls: HashMap<(Item, Item), ImplInfo>,
}

impl Interface {
    /// The declaration of a type.
    #[must_use]
    pub fn type_info(&self, item: &Item) -> Option<&TypeInfo> {
        self.types.get(item)
    }
}

/// What the program's declarations say, kept so that asking for it again after an edit of bodies
/// alone reads nothing again (goal interactive-evaluation).
#[salsa::tracked(returns(clone))]
pub fn interface_of(db: &dyn Db, program: Program) -> Arc<Interface> {
    let decls = stilt_hir::declarations(db, program);
    let mut members: HashMap<MemberKey, Vec<MemberInfo>> = HashMap::new();
    let mut member = |of: Option<&Item>, owner: &Item, m: &MemberInfo| {
        members
            .entry((of.cloned(), owner.clone(), m.name))
            .or_default()
            .push(unplaced::member(m));
    };
    for (owner, ms) in &decls.inherent {
        for m in ms {
            member(None, owner, m);
        }
    }
    for ((of, owner), info) in &decls.trait_impls {
        for m in &info.members {
            member(Some(of), owner, m);
        }
    }
    let interface = Interface {
        types: each(&decls.types, unplaced::type_info),
        traits: each(&decls.traits, unplaced::trait_info),
        effects: each(&decls.effects, unplaced::effect),
        constants: each(&decls.constants, unplaced::constant),
        functions: each(&decls.functions, unplaced::function),
        members,
        impls: each(&decls.trait_impls, unplaced::header),
    };
    Arc::new(interface)
}

/// A map with each value as `unplaced` gives it.
fn each<K: Clone + Eq + std::hash::Hash, V>(
    map: &HashMap<K, V>,
    unplaced: impl Fn(&V) -> V,
) -> HashMap<K, V> {
    map.iter().map(|(k, v)| (k.clone(), unplaced(v))).collect()
}

#[cfg(test)]
mod tests;
