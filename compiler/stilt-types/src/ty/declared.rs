//! Types back as declarations write them, for the rules that read declarations alone, as the
//! layout of C's structs does (c.records).

use stilt_hir::hir;

use super::{Table, Ty};

impl Table {
    /// The type as a declaration would write it, or `None` while a part of it is unknown. A type
    /// that C never holds and that no rule tells from another, as a function type, is `Self`.
    #[must_use]
    pub fn to_hir(&self, t: &Ty) -> Option<hir::Ty> {
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| self.to_hir(t))
                .collect::<Option<Vec<_>>>()
        };
        Some(match self.shape(t) {
            Ty::Var(_) => return None,
            Ty::Con(item, args) => hir::Ty::Con(item, all(&args)?),
            Ty::Tuple(ts) => hir::Ty::Tuple(all(&ts)?),
            Ty::Param(g) => hir::Ty::Param(g),
            Ty::Value(v) => hir::Ty::Value(v),
            Ty::Error => hir::Ty::Error,
            Ty::SelfTy | Ty::App(..) | Ty::Fn(_) | Ty::Spread(_) | Ty::Handler(_) => {
                hir::Ty::SelfTy
            }
        })
    }
}
