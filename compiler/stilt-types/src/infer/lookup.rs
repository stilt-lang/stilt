//! The member that a name finds on a type (traits.method-resolution), read with the edition of the
//! package that wrote it, among those that the code which writes the name sees
//! (program.visibility), and the names that a failed lookup compares.

use stilt_hir::decls::{MemberInfo, MemberKindInfo, TraitMethod};
use stilt_hir::hir::{Ident, Item, Name};
use stilt_pkg::edition::{self, Named};
use stilt_syntax::TextRange;

use super::State;
use crate::implements::Traits;
use crate::ty::Ty;

/// The member that a name finds on a type.
pub(super) enum Found<'d> {
    Inherent(&'d MemberInfo),
    ViaTrait(Item, &'d TraitMethod),
    Ambiguous(Vec<Item>),
    Missing,
}

/// Which members a lookup finds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reach {
    /// Those that the code which writes the name sees.
    Seen,
    /// Those that are private to other modules as well.
    All,
}

/// The type constructor at the head of a type.
pub(super) fn head(ty: &Ty) -> Option<Item> {
    match ty {
        Ty::Con(item, _) => Some(item.clone()),
        _ => None,
    }
}

impl<'a> State<'a> {
    pub(super) fn traits(&self) -> Traits<'_> {
        Traits {
            decls: self.env.decls,
            scope: &self.env.bound_args,
            table: &self.table,
        }
    }

    /// The traits that bound a rigid type, or the head of a constructor parameter applied
    /// (traits.constructor-parameters), which a method call on it finds methods of
    /// (traits.method-resolution).
    pub(super) fn bounded(&self, rigid: &Ty) -> Vec<Item> {
        let rigid = match rigid {
            Ty::App(head, _) => &**head,
            t => t,
        };
        self.env
            .bounds
            .iter()
            .filter(|(v, _)| v == rigid)
            .flat_map(|(_, traits)| traits.iter().cloned())
            .collect()
    }

    pub(super) fn trait_methods(&self, trait_item: &Item, name: &str) -> Vec<&'a TraitMethod> {
        let decls = self.env.decls;
        decls
            .trait_info(trait_item)
            .map(|info| info.methods.iter().filter(|m| &*m.name == name).collect())
            .unwrap_or_default()
    }

    /// The edition that a name is read with: its package's, or for a name that a template or a
    /// quote of another package wrote, that one's (editions.what-an-edition-changes).
    pub(super) fn edition_of(&self, name: &Ident) -> &'static str {
        name.edition.unwrap_or(self.env.edition)
    }

    /// Whether a name written at `at` sees what is private to the module `home`: one written in
    /// that module, or by a template or a quote of it (macros.hygiene).
    fn at_home(&self, home: Name, at: TextRange) -> bool {
        home == self.env.module || self.written.contains(&(at, home))
    }

    /// Whether a name written at `at` sees the member `m` (program.visibility).
    pub(super) fn sees_member(&self, m: &MemberInfo, at: TextRange) -> bool {
        m.is_pub || self.at_home(m.owner.home, at)
    }

    /// Whether a name written at `at` sees the trait `t`, one in scope (traits.traits-in-scope).
    pub(super) fn sees_trait(&self, t: &Item, at: TextRange) -> bool {
        self.at_home(t.home, at) || self.env.decls.trait_info(t).is_some_and(|i| i.is_pub)
    }

    /// The traits in scope that `ty` implements.
    pub(super) fn implemented(&self, ty: &Ty) -> impl Iterator<Item = &Item> {
        (self.env.traits.iter()).filter(|t| self.traits().has_impl(ty, t))
    }

    /// The member `name` of a type `ty` that the code which writes the name sees
    /// (traits.method-resolution).
    pub(super) fn find_method(&self, ty: &Ty, name: &Ident) -> Found<'a> {
        self.find(ty, name, Reach::Seen)
    }

    /// The member `name` of a type `ty`, or where the code sees none, one that is private to
    /// another module: an inherent one, which is E0213 (program.visibility), or one of a trait
    /// (traits.private-traits).
    pub(super) fn find_named(&self, ty: &Ty, name: &Ident) -> Found<'a> {
        match self.find(ty, name, Reach::Seen) {
            Found::Missing if !self.left_out(ty, &name.name) => self.find(ty, name, Reach::All),
            found => found,
        }
    }

    /// What the call `r.name(…)` finds for a receiver of type `ty`: nothing for a field that the
    /// code sees no method of the name beside (traits.method-resolution).
    pub(super) fn find_called(&self, ty: &Ty, name: &Ident) -> Found<'a> {
        let is_field = || {
            (self.record_fields(ty))
                .is_some_and(|fields| fields.iter().any(|(n, _)| *n == name.name))
        };
        match self.find(ty, name, Reach::Seen) {
            Found::Missing if !is_field() => self.find_named(ty, name),
            found => found,
        }
    }

    fn find(&self, ty: &Ty, name: &Ident, reach: Reach) -> Found<'a> {
        let edition = self.edition_of(name);
        let via = |traits: &[Item]| {
            let found: Vec<(Item, &'a TraitMethod)> = traits
                .iter()
                .flat_map(|t| {
                    self.trait_methods(t, &name.name)
                        .into_iter()
                        .map(move |m| (t.clone(), m))
                })
                .collect();
            match found.as_slice() {
                [] => Found::Missing,
                [(t, m)] => Found::ViaTrait(t.clone(), m),
                many => Found::Ambiguous(many.iter().map(|(t, _)| t.clone()).collect()),
            }
        };
        let implemented: Vec<Item> = self
            .implemented(ty)
            .filter(|t| reach == Reach::All || self.sees_trait(t, name.at))
            .cloned()
            .collect();
        let decls = self.env.decls;
        match self.table.shape(ty) {
            Ty::Con(item, _) => {
                let owner = (&*item.home, &*item.name);
                let members = decls.inherent_members(&item);
                let named = match edition::resolve(edition, owner, &name.name) {
                    Named::Declared(declared) => members.iter().find(|m| &*m.name == declared),
                    Named::Renamed { .. } => None,
                };
                let seen = |m: &&MemberInfo| reach == Reach::All || self.sees_member(m, name.at);
                match named.filter(seen) {
                    None => via(&implemented),
                    // One that a release added yields to a trait's, and to one that an error
                    // leaves out (editions.added-methods).
                    Some(m) if edition::yields(edition, owner, &name.name) => {
                        match via(&implemented) {
                            Found::Missing if self.left_out(ty, &name.name) => Found::Missing,
                            Found::Missing if reach == Reach::Seen => {
                                self.find(ty, name, Reach::All)
                            }
                            Found::Missing => Found::Inherent(m),
                            found => found,
                        }
                    }
                    Some(m) => Found::Inherent(m),
                }
            }
            Ty::App(head, _) if self.table.unsolved(&head).is_some() => Found::Missing,
            rigid @ (Ty::Param(_) | Ty::SelfTy | Ty::App(..)) => via(&self.bounded(&rigid)),
            Ty::Tuple(_) | Ty::Fn(_) | Ty::Spread(_) | Ty::Handler(_) => via(&implemented),
            Ty::Var(_) | Ty::Value(_) | Ty::Error => Found::Missing,
        }
    }

    /// Whether a method `name` that `ty` lacks is one that an error leaves out, whose uses have
    /// the error type (errors.error-type): a member of an impl with an error, for the type
    /// constructor of `ty` or for one that its error hides, or a method that a syntax error
    /// leaves without a signature, of an impl or of a trait that `ty` implements or is bounded
    /// by.
    pub(super) fn left_out(&self, ty: &Ty, name: &str) -> bool {
        let owner = head(ty);
        // A program's impls add no member to the library's types, so the library's own code
        // never meets one that an error leaves out, whatever type a broken impl names.
        let broken = !self.env.std
            && self
                .env
                .decls
                .broken()
                .iter()
                .any(|(o, n)| &**n == name && (o.is_none() || *o == owner));
        broken
            || match self.table.shape(ty) {
                rigid @ (Ty::Param(_) | Ty::SelfTy | Ty::App(..)) => {
                    (self.bounded(&rigid).iter()).any(|t| self.unknown_in(t, name))
                }
                _ => self.implemented(ty).any(|t| self.unknown_in(t, name)),
            }
    }

    /// Whether a trait has a method `name` that a syntax error leaves without a signature.
    pub(super) fn unknown_in(&self, trait_item: &Item, name: &str) -> bool {
        self.env
            .decls
            .trait_info(trait_item)
            .is_some_and(|info| info.unknown_methods.iter().any(|n| &**n == name))
    }

    /// The names of the methods of a receiver of type `ty`, or of all its members unless
    /// `methods_only`, that a name written at `at` sees, among which a failed lookup finds the
    /// closest (goal closest-candidates). In a package of an edition before a rename's, a method
    /// has both its names.
    pub(super) fn method_names(&self, ty: &Ty, at: TextRange, methods_only: bool) -> Vec<Name> {
        let decls = self.env.decls;
        let resolved = self.table.shape(ty);
        let traits: Vec<Item> = match &resolved {
            Ty::Param(_) | Ty::SelfTy | Ty::App(..) => self.bounded(&resolved),
            Ty::Var(_) | Ty::Error => Vec::new(),
            _ => (self.implemented(&resolved))
                .filter(|t| self.sees_trait(t, at))
                .cloned()
                .collect(),
        };
        let mut names: Vec<Name> = match &resolved {
            Ty::Con(item, _) => decls
                .inherent_members(item)
                .iter()
                .filter(|m| self.sees_member(m, at))
                .filter(|m| !methods_only || matches!(m.kind, MemberKindInfo::Method(_)))
                .flat_map(|m| {
                    let owner = (&*item.home, &*item.name);
                    let old = edition::old_name(self.env.edition, owner, &m.name);
                    [Some(m.name), old.map(Name::from)]
                })
                .flatten()
                .collect(),
            _ => Vec::new(),
        };
        for t in &traits {
            names.extend(self.trait_method_names(t));
        }
        names
    }

    pub(super) fn trait_method_names(&self, trait_item: &Item) -> Vec<Name> {
        let decls = self.env.decls;
        decls
            .trait_info(trait_item)
            .map(|info| info.methods.iter().map(|m| m.name).collect())
            .unwrap_or_default()
    }
}
