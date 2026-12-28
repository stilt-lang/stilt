//! The copy that lending a list to C may make (c.lending-methods): a `with_ptr` of a list of C
//! records allocates, at the call or the use as a value, whose element type is known there. The
//! copy that some targets need of a list of addresses isn't counted (facts.allocation).

use super::super::{Fact, Site};
use super::Finder;
use crate::tast::{Callee, Expr};
use crate::ty::{Table, Ty, is_prelude};

/// What a function under `without alloc` can do instead.
const HELP: &str = "A list of numbers is lent without a copy. Hold these values as a list of \
     numbers, or let the caller lend them and pass their `c.Ptr`.";

impl Finder<'_> {
    /// Records the copy that a use `e` of `c` with the type arguments `targs` makes, if it makes
    /// one.
    pub(super) fn lends(&self, e: &Expr, c: &Callee, targs: &[Ty]) {
        let (Callee::Member(owner, name), Some(t)) = (c, targs.first()) else {
            return;
        };
        if !is_prelude(owner, "List") || &**name != "with_ptr" {
            return;
        }
        let table = Table::default();
        let copied =
            (table.to_hir(t)).is_some_and(|t| stilt_hir::foreign::is_c_record(self.decls, &t));
        if !copied {
            return;
        }
        let shown = table.show(t, &|_| "_".into());
        self.push(Site {
            alloc: Some(Fact {
                this: format!("lending a copy of these `{shown}`s to C"),
                a: format!("lending a copy of `{shown}`s to C"),
            }),
            help: Some(HELP),
            ..Site::new(e.at, Vec::new())
        });
    }
}
