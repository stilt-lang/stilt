//! The methods of `std` that an edition renames (editions.renames): the error at an old name that
//! names nothing, and what `stilt migrate` rewrites.

use stilt_diag::{Diagnostic, Edit, Fix, codes};
use stilt_hir::decls::MemberInfo;
use stilt_hir::hir::Ident;
use stilt_pkg::edition::{Named, resolve};

use super::State;
use crate::ty::Ty;

impl State<'_> {
    /// Records a use of a method by a name that a later edition than the package's renames, which
    /// `stilt migrate` writes by the new one (editions.migrate).
    pub(super) fn record_rename(&mut self, name: &Ident, m: &MemberInfo) {
        if name.name != m.name {
            self.renamed.push((name.at, m.name));
        }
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
