//! A map's default (facts.defaults): `m[k]` on a binding that the body declares with
//! `Map.with_default(d)`, and that nothing in the body assigns again or passes `inout` but as the
//! receiver of a method of `Map`.

use stilt_hir::hir::LocalId;

use super::Need;
use super::code::is_map_method;
use super::indexes::Rules;
use super::walked::{Declared, Pending, Write, WriteKind};
use crate::tast::{Expr, ExprKind};

impl Rules<'_, '_> {
    /// The binding that `m` names, when the body of `p` declares it with `Map.with_default`, the
    /// map for which the default is the closest rule (facts.closest-rule).
    pub(super) fn defaulted(&self, p: &Pending<'_>, m: &Expr) -> Option<LocalId> {
        let ExprKind::Local(v) = m.kind else {
            return None;
        };
        let (body, declared) = self.walked.decls.get(&v)?;
        let (Declared::Let(init) | Declared::Var(init)) = declared else {
            return None;
        };
        (*body == p.body && is_with_default(init)).then_some(v)
    }

    /// facts.defaults: whether the default of the map `m` proves its key, or what it needs. A
    /// map the body doesn't declare with a default isn't the default's to prove.
    pub(super) fn default(&self, p: &Pending<'_>, m: &Expr, v: LocalId) -> Result<(), Need> {
        let replaces =
            |w: &&Write<'_>| w.body == p.body && w.root == v && w.fields.is_empty() && !w.indexed;
        let found = self
            .walked
            .log
            .iter()
            .filter(replaces)
            .find_map(|w| match w.kind {
                WriteKind::Assign(_) => Some(Need::DefaultAssigns(m.at, w.at)),
                WriteKind::Inout | WriteKind::Yield => Some(Need::DefaultInout(m.at, w.at)),
                WriteKind::Insert | WriteKind::MapMethod => None,
            });
        found.map_or(Ok(()), Err)
    }
}

/// Whether an expression is a call `Map.with_default(d)`.
fn is_with_default(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call(c, _, _, _) if is_map_method(c, "with_default"))
}
