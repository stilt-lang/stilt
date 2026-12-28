//! Stored calls (facts.stored-calls): the calls through function values made elsewhere, each
//! with the limits of the called value's type, inferred as the implicit effects are, from each
//! body's own and those of the items it names. A stored call is open for each limit that its
//! type doesn't name, which a value of a type that names it may not make
//! (facts.limited-function-values).

use std::collections::BTreeMap;

use stilt_hir::hir::{Limits, Name};
use stilt_syntax::TextRange;

use super::fixed::{Summary, Via};
use super::limits::describe;
use super::{Effect, Effects, Fact, Key, Site};

/// A call through a function value that an operation makes: a stored call, or one through a
/// non-escaping parameter of the body's own function, which is none but which a limited closure
/// inside the body may not make either (facts.limited-function-values).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StoredCall {
    /// The limits of the called value's type.
    pub(crate) limits: Limits,
    /// What the operation is, as "this call through the field `f`".
    pub(crate) fact: Fact,
    /// Whether it goes through a non-escaping parameter of the body's function.
    pub(crate) param: bool,
    /// The local binding it goes through, if any: a closure's own parameter among them, whose
    /// argument the closure's caller gives (facts.limited-function-values).
    pub(crate) local: Option<stilt_hir::hir::LocalId>,
}

/// The stored calls of each item that has any: each set of limits once, with how the item has a
/// call with them, through its own code or an item it names.
pub(crate) type Stores = BTreeMap<Key, BTreeMap<Limits, Via>>;

/// The stored calls of a body's own code: each set of limits once, with its first operation.
pub(super) fn own(sites: &[Site]) -> Vec<(Limits, Option<Fact>)> {
    let mut found: Vec<(Limits, Option<Fact>)> = Vec::new();
    for call in sites.iter().filter_map(|s| s.stored.as_ref()) {
        if !call.param && !found.iter().any(|(l, _)| *l == call.limits) {
            found.push((call.limits, Some(call.fact.clone())));
        }
    }
    found
}

/// facts.stored-calls: the stored calls of every item, as a least fixed point over the items that
/// each body names. A `without` limits none of them (facts.calls-through-function-values). Each
/// set of limits an item gains keeps the item it comes through, which had it in an earlier step,
/// so that following them always ends at an item whose own code makes the call.
pub(super) fn reach(summaries: &[Summary]) -> Stores {
    let mut stores = Stores::new();
    for s in summaries.iter().filter(|s| !s.stored.is_empty()) {
        let own = s.stored.iter().map(|(l, f)| (*l, Via::Own(f.clone())));
        stores.insert(s.key.clone(), own.collect());
    }
    loop {
        let mut found: Vec<(Key, Limits, Key)> = Vec::new();
        for s in summaries {
            let held = stores.get(&s.key);
            for n in &s.names {
                for l in stores.get(n).into_iter().flat_map(BTreeMap::keys) {
                    let known = held.is_some_and(|h| h.contains_key(l))
                        || found.iter().any(|(k, m, _)| *k == s.key && m == l);
                    if !known {
                        found.push((s.key.clone(), *l, n.clone()));
                    }
                }
            }
        }
        if found.is_empty() {
            return stores;
        }
        for (key, limits, through) in found {
            let held = stores.entry(key).or_default();
            held.insert(limits, Via::Through(through));
        }
    }
}

impl Effects {
    /// The sets of limits of the stored calls of `key`.
    pub(crate) fn stored_of(&self, key: &Key) -> Vec<Limits> {
        self.stored
            .get(key)
            .map(|held| held.keys().copied().collect())
            .unwrap_or_default()
    }

    /// A stored call of `key` open for `effect`, if it has one: its limits, the item whose own
    /// code makes it, and that code's operation.
    pub(crate) fn open_call<'k>(
        &'k self,
        key: &'k Key,
        effect: Effect,
    ) -> Option<(Limits, &'k Key, &'k Fact)> {
        let held = self.stored.get(key)?;
        let limits = *held.keys().find(|l| !effect.limited(**l))?;
        let (origin, fact) = self.stored_origin(key, limits);
        Some((limits, origin, fact.unwrap_or(&NATIVE_FACT)))
    }

    /// The item whose own code makes the stored call of `key` with `limits`, and its operation.
    fn stored_origin<'k>(
        &'k self,
        mut key: &'k Key,
        limits: Limits,
    ) -> (&'k Key, Option<&'k Fact>) {
        loop {
            match self.stored.get(key).and_then(|held| held.get(&limits)) {
                Some(Via::Through(next)) => key = next,
                Some(Via::Own(fact)) => return (key, fact.as_ref()),
                None => return (key, None),
            }
        }
    }
}

/// What a stored call does that leaves it open, for a native function, whose call is it.
static NATIVE_FACT: std::sync::LazyLock<Fact> =
    std::sync::LazyLock::new(|| Fact::definite("a call of a stored function value".to_owned()));

/// What each operation of a body makes or inherits of stored calls, as `show` writes it, with
/// where the operation is and the limits of the called value's type (facts.visibility). `module`
/// is the body's module, whose items are named without it.
pub(crate) fn stored_causes(
    module: Name,
    effects: &Effects,
    sites: &[Site],
) -> Vec<(TextRange, Limits, String)> {
    let mut found = Vec::new();
    for site in sites {
        if let Some(call) = site.stored.as_ref().filter(|c| !c.param) {
            found.push((site.at, call.limits, call.fact.a.clone()));
        }
        for key in &site.names {
            for limits in effects.stored_of(key) {
                let (origin, fact) = effects.stored_origin(key, limits);
                let fact = fact.unwrap_or(&NATIVE_FACT);
                found.push((site.at, limits, made(module, key, origin, fact)));
            }
        }
    }
    found
}

/// What `key` does that makes a stored call: `operation` of the code of `origin`, the item whose
/// own code makes it.
pub(super) fn made(module: Name, key: &Key, origin: &Key, operation: &Fact) -> String {
    let shown = describe(&module, key);
    if origin == key {
        format!("{shown} makes {}", operation.a)
    } else {
        format!(
            "{shown} makes {}, in {}",
            operation.a,
            describe(&module, origin)
        )
    }
}
