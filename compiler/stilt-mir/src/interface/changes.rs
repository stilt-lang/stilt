//! What an edit changed of a program's [`Interface`].

use std::collections::HashMap;
use std::hash::Hash;

use stilt_hir::hir::Item;

use super::Interface;

impl Interface {
    /// What `now` doesn't declare as this does, each as a message names it after "the edit", as
    /// "changed the signature of `f`" or "removed the type `Order`", in the order of these texts.
    /// A declaration that only `now` has is no change: no code compiled before it names it.
    #[must_use]
    pub fn changes(&self, now: &Interface) -> Vec<String> {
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
        out.sort_unstable();
        out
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
