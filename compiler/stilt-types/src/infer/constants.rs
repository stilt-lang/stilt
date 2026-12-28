//! A constant's value: a constant expression (declarations.constant-expressions), checked against
//! the constant's type.

use stilt_diag::codes;
use stilt_hir::hir;

use super::{Cx, State};
use crate::constants::operands;
use crate::tast::{Callee, Code, Definition, Expr, ExprKind};
use crate::ty::Ty;

impl State<'_> {
    pub(super) fn constant(
        &mut self,
        body: &hir::Body,
        ty: &hir::Ty,
        value: &hir::Expr,
    ) -> Definition<Code> {
        let ty = Ty::from_hir(ty, None);
        let mut cx = Cx::new(ty.clone());
        let mut v = self.check(&mut cx, &ty, value);
        self.finish();
        if let Some(part) = self.non_constant(&v, false) {
            let message = match &part.kind {
                ExprKind::Call(callee @ Callee::TraitMethod(_, name, _), ..)
                    if self.is_trait_constant(callee) =>
                {
                    format!(
                        "`Self.{name}` has a value for each impl, so a constant of the trait can't \
                         compute with it"
                    )
                }
                _ => "a constant's value is built only from literals, constants, integer \
                      operators, tuples, lists, records and variants"
                    .to_owned(),
            };
            self.error(codes::E0326, part.at, message);
        }
        self.outcome(body, |f| {
            f.expr(&mut v);
            Code::Expr(Box::new(v))
        })
    }

    /// declarations.constant-expressions: the first part of a constant's value, in evaluation
    /// order, that a constant expression can't hold. A trait's constant is read as a constant is
    /// (traits.trait-constants), though a use of it calls the impl's member. `operand` tells
    /// whether `e` is in an operand of an integer operator, which names a trait's constant only on
    /// a type that is known, since it has a value for each impl (declarations.constant-arithmetic).
    fn non_constant<'e>(&self, e: &'e Expr, operand: bool) -> Option<&'e Expr> {
        use ExprKind as E;
        let each = |es: &'e [Expr]| es.iter().find_map(|e| self.non_constant(e, operand));
        match &e.kind {
            E::Int(_)
            | E::Float(_)
            | E::Str(_)
            | E::Bool(_)
            | E::Constant(_)
            | E::MemberConstant(..)
            | E::Error => None,
            E::Call(callee @ Callee::TraitMethod(_, _, ty), _, args, _)
                if args.is_empty() && self.is_trait_constant(callee) =>
            {
                let known = matches!(self.table.shape(ty), Ty::Con(..) | Ty::Error);
                (operand && !known).then_some(e)
            }
            E::Unary(hir::UnaryOp::Neg, x) => self.non_constant(x, operand),
            E::Tuple(es) | E::List(es) | E::Construct(_, _, es) => each(es),
            E::Record(_, _, fields) => {
                (fields.iter()).find_map(|(_, e)| self.non_constant(e, operand))
            }
            // An error in an operand gives the operation the error type, which is no second one.
            _ => match (self.table.shape(&e.ty), operands(e)) {
                (ty, Some(of)) if ty == Ty::Error || ty.integer_name().is_some() => {
                    (of.into_iter()).find_map(|x| self.non_constant(x, true))
                }
                _ => Some(e),
            },
        }
    }
}
