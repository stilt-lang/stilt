//! The print of a record's update (records.update), and of the forms that read a type or a value
//! parameter: a spread (variadics.spread-expressions), a value parameter
//! (generics.value-parameters-in-body), a type's shape and name (meta.shape-and-name) and a bound
//! test (meta.bound-tests).

use std::fmt::Write as _;

use stilt_hir::hir::GenericId;

use super::Printer;
use crate::tast::{Expr, ExprKind};

impl Printer<'_> {
    fn parameter(&mut self, id: &GenericId) {
        let name = (self.names)(id);
        let _ = write!(self.out, "'{name} ");
    }

    /// An update, or a form that reads a parameter. Only an expression with an error is neither.
    pub(super) fn generic(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Update(base, fields) => {
                self.tag("update");
                self.expr(base);
                for (name, value) in fields {
                    self.text(name);
                    self.expr(value);
                }
                self.tag("end");
            }
            ExprKind::Spread(s) => {
                self.tag("spread");
                self.ty(&s.pack);
                self.parameter(&s.of);
                for &pack in &s.mapped {
                    self.local(pack);
                }
                self.tag("of");
                self.expr(&s.body);
            }
            ExprKind::ValueParam(id) => {
                self.tag("value");
                self.parameter(id);
            }
            ExprKind::Reflect(what, ty) => {
                let _ = write!(self.out, "{what:?} ");
                self.ty(ty);
            }
            ExprKind::Bound(ty, traits) => {
                self.tag("bound");
                self.ty(ty);
                for (of, args) in traits {
                    self.item(of);
                    self.tys(args);
                }
                self.tag("end");
            }
            _ => self.tag("!"),
        }
    }
}
