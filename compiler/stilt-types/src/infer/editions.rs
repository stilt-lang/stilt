//! The methods of `std` that an edition renames (editions.renames): the error at an old name that
//! names nothing, and what the names that a later edition reads otherwise mean, which
//! `stilt migrate` keeps.

use stilt_diag::{Diagnostic, Edit, Fix, codes};
use stilt_hir::decls::{MemberInfo, TraitMethod};
use stilt_hir::hir::{Ident, Item};
use stilt_pkg::edition::{self, Named, resolve};

use super::State;
use super::members::Unqualified;
use crate::dated::{Dated, Form, Means, Qualified};
use crate::ty::Ty;

impl State<'_> {
    /// Records a use of an inherent method of `std` by a name that a later edition than the
    /// package's renames, which `stilt migrate` writes by the new one (editions.migrate).
    pub(super) fn dated_method(&mut self, name: &Ident, m: &MemberInfo) {
        if name.name == m.name {
            self.dated_other(name);
        } else {
            self.dated(name, Means::Renamed(m.name));
        }
    }

    /// Records a use of the method `m` of a trait by a name that a later edition than the package's
    /// gives to a method of the type `ty`, which `stilt migrate` writes in the qualified form
    /// (editions.added-methods and editions.migrate).
    pub(super) fn dated_trait(
        &mut self,
        name: &Ident,
        ty: &Ty,
        (item, m): (&Item, &TraitMethod),
        call: &Unqualified<'_>,
    ) {
        let taken = match self.table.shape(ty) {
            Ty::Con(owner, _) => edition::yields(
                self.edition_of(name),
                (&owner.home, &owner.name),
                &name.name,
            ),
            _ => false,
        };
        if !taken {
            return self.dated_other(name);
        }
        // A trait in scope is the module's own, the prelude's, or a module's that it imports.
        let tr = self
            .spelled(item)
            .unwrap_or_else(|| format!("{}.{}", item.home, item.name));
        let key_path = self.key_path_of(call);
        let form = if self.sees_trait(item, name.at) {
            let root = key_path.filter(|(_, first)| *first).map(|(at, _)| at);
            let edits = (call.qualified(&tr, m, root)).filter(|_| name.source.is_none());
            let edits = edits.map(|all| all.into_iter().map(|e| (e.range, e.text)).collect());
            match (edits, key_path) {
                (None, _) => Form::Written,
                (Some(edits), Some((at, _))) => Form::KeyPath(at, edits),
                (Some(edits), None) => Form::Call(edits),
            }
        } else {
            Form::Private(item.home)
        };
        let path = format!("{tr}.{}", m.name);
        self.dated(name, Means::Yielding(Qualified { path, form }));
    }

    /// Records a use of a name that an edition renames for another type, or that is a field's.
    pub(super) fn dated_other(&mut self, name: &Ident) {
        if edition::takes(self.edition_of(name), &name.name) {
            self.dated(name, Means::Kept);
        }
    }

    fn dated(&mut self, name: &Ident, means: Means) {
        self.dated.push(Dated {
            name: name.name,
            at: name.at,
            source: name.source.clone(),
            means,
        });
    }

    /// E0314 at the old name of a method of `ty`, which names nothing in the edition that `name`
    /// is read with, with the method's new name as its fix. False for any other name.
    pub(super) fn old_name(&mut self, ty: &Ty, name: &Ident) -> bool {
        let Ty::Con(item, _) = self.table.shape(ty) else {
            return false;
        };
        let old = &*name.name;
        let owner = (&*item.home, &*item.name);
        let Named::Renamed { to, edition } = resolve(self.edition_of(name), owner, old) else {
            return false;
        };
        // The one whose old name says something else than what it does.
        let removal = owner == ("std.prelude", "List") && old == "remove";
        let (message, help) = if removal {
            (
                format!("`List.remove` takes an index, and edition {edition} names it `{to}`"),
                "To take out the elements equal to a value, use `retain`.",
            )
        } else {
            (
                format!("edition {edition} renames `{}.{old}` to `{to}`", item.name),
                "The old name names the method only in a package of an earlier edition, where \
                 both names do.",
            )
        };
        let fix = Fix::new(format!("write `{to}`"), vec![Edit::replace(name.at, to)]);
        let d = Diagnostic::new(codes::E0314, name.at, message)
            .with_help(help)
            .with_fix(fix);
        self.errors.push(d);
        true
    }
}
