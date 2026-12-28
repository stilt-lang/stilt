//! A package's API, and the change a version needs (versions.api and versions.change-needed).
//!
//! The API is what another package can use: each module, with its tier; each `pub` item, member,
//! trait member and visible trait impl, by its address, with its signature written so that it
//! doesn't depend on the names of generics and parameters, and its limitable facts, those of
//! its inferred facts that a `without` can name, with the limits for which it has a stored call
//! open (versions.limitable-facts); and what the package's own code needs a grant for: its
//! capabilities, `io` without one (facts.own-capabilities), and an `unsafe` block
//! (c.unsafe-in-api). The compiler fills it in.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::version::Change;

/// The [`Place::of`] of a module.
pub const MODULE: &str = "module";
/// The [`Place::of`] of a type, a trait or an effect, and of its members.
pub const TYPE: &str = "type";
/// The [`Place::of`] of a function, a constant or a macro.
pub const VALUE: &str = "value";

/// What gives the APIs of packages: the compiler, which checks each as the root of a program.
pub trait Apis {
    /// The API of the package in `dir`, or the code and the place of its first error, as
    /// `E0311 at csv/src/read.lt:14:22`, when it has errors.
    ///
    /// # Errors
    ///
    /// The first error of the package, checked as a program of its own
    /// (packages.dependencies-with-errors).
    fn api(&mut self, dir: &Path) -> Result<Api, String>;
}

/// The APIs of a reader that checks no version against another, as a reader of a program's
/// files alone needs.
#[derive(Debug)]
pub struct Unchecked;

impl Apis for Unchecked {
    fn api(&mut self, _: &Path) -> Result<Api, String> {
        Ok(Api::default())
    }
}

/// What an entry of an API is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A module.
    Module,
    /// An item of a module: a function, type, trait or constant.
    Item,
    /// A function or constant of an inherent impl.
    Member,
    /// A function or constant that a trait declares, which every impl of the trait holds.
    TraitMember,
    /// An impl of a trait for a type.
    Impl,
}

/// Where an entry of an API is. A module, a type, a value and an impl may share an address, and so
/// may the impls of two traits of one name, so an address alone tells no entry from another.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The address, as messages write it.
    pub address: String,
    /// What is at the address: `module`, `type`, `value`, or an impl's trait and type in full.
    pub of: String,
}

impl Place {
    /// The place of the type, the trait or the impl that holds the member at this one.
    fn holder(&self) -> Self {
        let owner = self.address.rsplit_once('.').map_or("", |(owner, _)| owner);
        Self {
            address: owner.to_owned(),
            of: self.of.clone(),
        }
    }
}

/// What an entry takes over when a version adds it: calls that name something else without it, in
/// the packages that depend on this one (versions.change-needed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Takes {
    /// The type that the entry is a function of. No earlier call names a type that the same version
    /// adds.
    pub of: Place,
    /// What the calls named.
    pub what: Taken,
}

/// What calls named before a version added a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    /// A field of the function's name, whose value they call.
    Field,
    /// `T.shape()` or `T.name()` of `std.meta` (meta.shape-and-name).
    Reflection,
}

/// An entry of an API: what another package can use at one address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// What the entry is.
    pub kind: Kind,
    /// What can break: a signature, a type's fields or variants, a trait member's signature, an
    /// impl's bounds, or a module's tier.
    pub shape: String,
    /// Its limitable facts, as `without` names them, such as `panic`, `div` and `clock`, in the
    /// order that `stilt show` prints them.
    pub facts: Vec<String>,
    /// The limits for which it has a stored call open, as `without` names them, in the order
    /// that `stilt show` prints facts (facts.stored-calls; versions.limitable-facts).
    pub stored: Vec<String>,
    /// For a trait member, whether it has a default, and for a member of an impl, whether it is
    /// the trait's default, which the impl doesn't write.
    pub default: bool,
    /// For a member of an impl, the place of the one that its trait declares, which is an entry of
    /// the API when the trait is the package's.
    pub declared: Option<Place>,
    /// What it takes over when a version adds it.
    pub takes: Option<Takes>,
}

/// A package's API.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Api {
    /// The entries of the API, by their places.
    pub entries: BTreeMap<Place, Entry>,
    /// The addresses of its `pub` constants and variants, which a path followed by more names reads
    /// after a type, a trait or an effect of the same address (declarations.name-lookup).
    pub values: BTreeSet<String>,
    /// What the package's own code needs a grant for, as a grant writes it: each capability it has,
    /// and `io` when it performs `io` without one (facts.own-capabilities).
    pub needs: BTreeSet<String>,
    /// Whether the package's own code holds an `unsafe` block, counted as its capabilities are
    /// (c.unsafe-in-api).
    pub unsafe_code: bool,
}

/// One change between two APIs, by the address it is at, and what it does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// The change of version that the change needs.
    pub needs: Change,
    /// The address the change is at.
    pub address: String,
    /// What the change does.
    pub what: String,
    /// What messages say of the version before: that it `has` what the change is at, that it `lacks`
    /// it, or whether its own code `does` what the change starts or stops.
    pub before: &'static str,
}

impl Step {
    /// What the change does, for messages, as in removes `json.decode.parse_int`.
    #[must_use]
    pub fn described(&self) -> String {
        if self.address.is_empty() {
            self.what.clone()
        } else {
            format!("{} `{}`", self.what, self.address)
        }
    }

    /// What the change does, and what `previous`, the version before, has of it, as in removes
    /// `json.decode.parse_int`, which 1.1.0 has.
    #[must_use]
    pub fn against(&self, previous: &str) -> String {
        format!("{}, which {previous} {}", self.described(), self.before)
    }
}

/// The changes from `old` to `new`, in the order of their addresses (versions.change-needed).
#[must_use]
pub fn changes(old: &Api, new: &Api) -> Vec<Step> {
    let mut steps = Vec::new();
    let step = |needs, address: &str, what: &str| Step {
        needs,
        address: address.to_owned(),
        what: what.to_owned(),
        before: "has",
    };
    for (place, before) in &old.entries {
        let address = &*place.address;
        let Some(after) = new.entries.get(place) else {
            if !told(old, new, place, before) {
                steps.push(step(Change::Major, address, "removes"));
            }
            continue;
        };
        if before.shape != after.shape {
            let what = if before.kind == Kind::Module {
                tier_change(&before.shape, &after.shape)
            } else {
                (Change::Major, "changes")
            };
            steps.push(step(what.0, address, what.1));
        }
        effects(&mut steps, address, before, after);
        if before.kind == Kind::TraitMember && before.default != after.default {
            let (needs, what) = if after.default {
                (Change::Minor, "gives a default to")
            } else {
                (Change::Major, "takes the default from")
            };
            steps.push(step(needs, address, what));
        }
    }
    for (place, entry) in &new.entries {
        if !old.entries.contains_key(place) && !told(new, old, place, entry) {
            let (needs, what) = added(old, new, place, entry);
            steps.push(Step {
                before: "lacks",
                ..step(needs, &place.address, what)
            });
        }
    }
    steps.extend(own_code(old, new));
    steps.sort_by(|a, b| a.address.cmp(&b.address));
    steps
}

/// Whether another change tells that `with` has the entry at `place` and `without` lacks it. An impl
/// has the defaults of its trait that it doesn't write, so they come and go with the impl, or with
/// the member of a trait of the package. An impl that stays gains and loses those of another
/// package's trait with no other change here (versions.change-needed).
fn told(with: &Api, without: &Api, place: &Place, entry: &Entry) -> bool {
    let inherited = entry.kind == Kind::Member && entry.default;
    let of_package = |member: &Place| with.entries.contains_key(member);
    inherited
        && (!without.entries.contains_key(&place.holder())
            || entry.declared.as_ref().is_some_and(of_package))
}

/// What an entry that a version adds needs. One that code in other packages can't have named
/// something else for breaks none, or fails at their check (versions.minor-changes-that-break).
fn added(old: &Api, new: &Api, place: &Place, entry: &Entry) -> (Change, &'static str) {
    let known = |of: &Place| old.entries.contains_key(of) || !new.entries.contains_key(of);
    match &entry.takes {
        // Every impl holds the members of its trait, unless the version adds the trait as well.
        _ if entry.kind == Kind::TraitMember => {
            let needs = if known(&place.holder()) {
                Change::Major
            } else {
                Change::Minor
            };
            (needs, "adds")
        }
        // A path followed by more names reads a type before a value.
        _ if place.of == TYPE && old.values.contains(&place.address) => {
            (Change::Major, "adds, beside the value of its name,")
        }
        // An impl that the version adds takes over what its members do.
        Some(takes) if known(&takes.of) && known(&place.holder()) => match takes.what {
            Taken::Field => (Change::Major, "adds, beside the field of its name,"),
            Taken::Reflection => (Change::Major, "adds, before `std.meta`'s,"),
        },
        _ => (Change::Minor, "adds"),
    }
}

/// The steps of what the package's own code does: a capability, `io` without one, or an `unsafe`
/// block that it gains (facts.own-capabilities and c.unsafe-in-api) breaks the manifests that don't
/// grant it, and one that it loses breaks none.
fn own_code(old: &Api, new: &Api) -> Vec<Step> {
    let does = |need: &str, gained: bool| match (need, gained) {
        ("io", true) => "perform `io`".to_owned(),
        ("io", false) => "stop performing `io`".to_owned(),
        (_, true) => format!("use `{need}`"),
        (_, false) => format!("stop using `{need}`"),
    };
    let mut found: Vec<(bool, String)> = (new.needs.difference(&old.needs))
        .map(|n| (true, does(n, true)))
        .chain((old.needs.difference(&new.needs)).map(|n| (false, does(n, false))))
        .collect();
    if new.unsafe_code != old.unsafe_code {
        let what = if new.unsafe_code {
            "hold an `unsafe` block"
        } else {
            "stop holding `unsafe` blocks"
        };
        found.push((new.unsafe_code, what.to_owned()));
    }
    (found.into_iter())
        .map(|(gained, what)| Step {
            needs: if gained { Change::Major } else { Change::Minor },
            address: String::new(),
            what: format!("makes the package's own code {what}"),
            before: if gained { "doesn't" } else { "does" },
        })
        .collect()
}

/// The steps of the limitable facts that an entry gains or loses, and of the limits for which
/// it opens or closes a stored call: a gained fact breaks the callers that a limit bars it from,
/// and a newly open stored call the values of function types that name the limit
/// (facts.limited-function-values), while a lost one breaks none.
fn effects(steps: &mut Vec<Step>, address: &str, before: &Entry, after: &Entry) {
    let gained = (after.facts.iter()).filter(|f| !before.facts.contains(f));
    let lost = (before.facts.iter()).filter(|f| !after.facts.contains(f));
    let opened = (after.stored.iter()).filter(|f| !before.stored.contains(f));
    let closed = (before.stored.iter()).filter(|f| !after.stored.contains(f));
    let changed = (gained.map(|f| (Change::Major, format!("gains `{f}` in"))))
        .chain(lost.map(|f| (Change::Minor, format!("loses `{f}` in"))))
        .chain(opened.map(|f| (Change::Major, format!("opens a stored call for `{f}` in"))))
        .chain(closed.map(|f| {
            (
                Change::Minor,
                format!("closes the stored calls for `{f}` in"),
            )
        }));
    for (needs, what) in changed {
        steps.push(Step {
            needs,
            address: address.to_owned(),
            what,
            before: "has",
        });
    }
}

/// What a change of a module's tier needs: a rise breaks the packages that use it.
fn tier_change(before: &str, after: &str) -> (Change, &'static str) {
    const TIERS: [&str; 4] = ["core", "advanced", "meta", "systems"];
    let rank = |t: &str| TIERS.iter().position(|x| *x == t).unwrap_or(0);
    if rank(after) > rank(before) {
        (Change::Major, "raises the tier of")
    } else {
        (Change::Minor, "lowers the tier of")
    }
}

/// The change from `old` to `new` that the version must make at least.
#[must_use]
pub fn needed(steps: &[Step]) -> Change {
    steps.iter().map(|s| s.needs).max().unwrap_or(Change::Patch)
}

/// The step that a message names, of those that need `needs`: the first. When that one is of the
/// package's own code, a function that gains a fact comes before it (versions.checks-across-releases).
#[must_use]
pub fn first(steps: &[Step], needs: Change) -> Option<&Step> {
    let mut of = steps.iter().filter(|s| s.needs == needs);
    let first = of.next()?;
    let gains = first
        .address
        .is_empty()
        .then(|| of.find(|s| s.what.starts_with("gains ")));
    gains.flatten().or(Some(first))
}

#[cfg(test)]
mod tests;
