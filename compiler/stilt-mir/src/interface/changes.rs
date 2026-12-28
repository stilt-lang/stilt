//! What an edit changed of a program's [`Interface`].

use std::collections::{BTreeMap, HashMap};
use std::hash::Hash;

use stilt_hir::hir::Item;
use stilt_types::promises::Key;

use super::Interface;

impl Interface {
    /// What `now` doesn't declare as this does, each as a message names it after "the edit", as
    /// "changed the signature of `f`" or "removed the type `Order`", in the order of these texts.
    /// A declaration that only `now` has is no change: no code compiled before it names it.
    /// `answered` are the impls of `Hash`, `Eq` and `Ord` that answer otherwise in `now`, as
    /// [`crate::Answers::changed`] gives them.
    #[must_use]
    pub fn changes(&self, now: &Interface, answered: &[(Item, Item)]) -> Vec<String> {
        let mut out = Vec::new();
        let own = |i: &Item| format!("`{}`", i.name);
        let mut all = Changes(&mut out);
        all.among(&self.types, &now.types, "type", "the type", own);
        all.among(&self.traits, &now.traits, "trait", "the trait", own);
        all.among(&self.effects, &now.effects, "effect", "the effect", own);
        let of = "the type of the constant";
        all.among(&self.constants, &now.constants, "constant", of, own);
        let of = "the signature of";
        all.among(&self.functions, &now.functions, "function", of, own);
        all.among(&self.members, &now.members, "member", of, |(_, t, m)| {
            format!("`{}.{m}`", t.name)
        });
        all.among(
            &self.impls,
            &now.impls,
            "impl of",
            "the impl of",
            |(t, c)| format!("`{}` for `{}`", t.name, c.name),
        );
        self.facts(&self.described, now, &now.described, |f| {
            out.push(format!(
                "changed the type parameters that {f} reflects on or names"
            ));
        });
        self.facts(&self.in_place, now, &now.in_place, |f| {
            out.push(format!("changed the parameters that {f} writes in place"));
        });
        if self.tested != now.tested {
            out.push("changed the traits that bound tests name".to_owned());
        }
        // An impl that is gone is told as one.
        let answered = answered.iter().filter(|i| now.impls.contains_key(i));
        out.extend(
            answered.map(|(of, owner)| {
                format!("changed what `{}` answers for `{}`", of.name, owner.name)
            }),
        );
        out.sort_unstable();
        out
    }

    /// Gives `changed` the name of each function that both interfaces declare, of which `before`
    /// and `after`, this one's facts and those of `now`, say something else.
    fn facts<V: PartialEq>(
        &self,
        before: &BTreeMap<Key, V>,
        now: &Interface,
        after: &BTreeMap<Key, V>,
        mut changed: impl FnMut(String),
    ) {
        let new = after.keys().filter(|k| !before.contains_key(k));
        for key in before.keys().chain(new) {
            if before.get(key) != after.get(key) && self.declares(key) && now.declares(key) {
                changed(named(key));
            }
        }
    }

    /// Whether the interface declares the function `key`, or for a trait's method, which every
    /// method of its impl shares a dictionary with, the impl or the trait.
    fn declares(&self, key: &Key) -> bool {
        match key {
            Key::Function(f) => self.functions.contains_key(f),
            Key::Member(t, m) => self.members.contains_key(&(None, t.clone(), *m)),
            Key::ImplMethod(of, t, _) => self.impls.contains_key(&(of.clone(), t.clone())),
            Key::DefaultMethod(of, _) => self.traits.contains_key(of),
            Key::BuiltIn(..) => false,
        }
    }
}

/// A function as a message names it.
fn named(key: &Key) -> String {
    match key {
        Key::Function(f) => format!("`{}`", f.name),
        Key::Member(t, m)
        | Key::ImplMethod(_, t, m)
        | Key::DefaultMethod(t, m)
        | Key::BuiltIn(t, m) => format!("`{}.{m}`", t.name),
    }
}

/// The changes found so far.
struct Changes<'a>(&'a mut Vec<String>);

impl Changes<'_> {
    /// Adds each declaration of `before` that `now` lacks, as a `kind`, or has another of, as
    /// `what`, each named by `name`.
    fn among<K: Eq + Hash, V: PartialEq>(
        &mut self,
        before: &HashMap<K, V>,
        now: &HashMap<K, V>,
        kind: &str,
        what: &str,
        name: impl Fn(&K) -> String,
    ) {
        for (key, declared) in before {
            match now.get(key) {
                Some(d) if d == declared => {}
                Some(_) => self.0.push(format!("changed {what} {}", name(key))),
                None => self.0.push(format!("removed the {kind} {}", name(key))),
            }
        }
    }
}
