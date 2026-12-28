//! Calls of foreign functions, which C gives (c.calls): a call of one calls the function that its
//! C symbol names (c.foreign-symbols), with its C types, which the back ends pass and take as C
//! does, and a use of one as a value makes code that calls it so.

use stilt_hir::decls::Lookup;
use stilt_hir::hir::Item;

use super::Lower;
use crate::CType;
use crate::items::{FnRef, Foreign};

impl Lower<'_> {
    /// What calls `f`, if it is a foreign function.
    pub(crate) fn foreign_ref(&self, f: &FnRef) -> Option<FnRef> {
        let FnRef::Function(item) = f else {
            return None;
        };
        Some(FnRef::Foreign(Box::new(self.foreign(item)?)))
    }

    fn foreign(&self, item: &Item) -> Option<Foreign> {
        let decls = self.decls();
        let sig = decls.function(item).filter(|s| s.foreign)?;
        Some(Foreign {
            item: item.clone(),
            name: (sig.symbol.clone()).unwrap_or_else(|| item.name.to_string()),
            params: (sig.params.iter().filter_map(|(_, t)| CType::passed(t))).collect(),
            result: CType::passed(&sig.ret),
        })
    }
}
