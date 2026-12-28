//! The integer operators in constants' values (declarations.constant-arithmetic): once a
//! constant's value has its types and no error, each of its operations is computed, and the first
//! that would panic is E0355.

use stilt_db::{Db, Program};
use stilt_diag::{Diagnostic, codes};
use stilt_hir::hir::{UnaryOp, Value};
use stilt_hir::values::{
    ConstValue, Constant, Fault, IntType, expanded_value, int_literal, is_integer_operator,
};
use stilt_syntax::TextRange;

use crate::tast::{Callee, Code, Definition, Expr, ExprKind, TypedBody};
use crate::ty::Ty;

/// Reports the first operation of a constant's value, in evaluation order, that would panic, and
/// makes the constant's body one with an error.
pub(crate) fn compute(
    db: &dyn Db,
    program: Program,
    body: &mut TypedBody,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Definition::Code(Code::Expr(e)) = &body.code else {
        return;
    };
    if let Err(Stop::Error(at, message)) = (Compute { db, program }).each(e) {
        diagnostics.push(Diagnostic::new(codes::E0355, at, message));
        body.code = Definition::Broken;
    }
}

/// Why a value isn't computed.
enum Stop {
    /// An operation, or a constant that an operand names, that panics.
    Error(TextRange, String),
    /// An error that another constant's declaration reports.
    Reported,
}

/// The operands of `e`, from left to right, if it is one of the integer operators
/// (declarations.constant-arithmetic), whatever its operands' types.
pub(crate) fn operands(e: &Expr) -> Option<Vec<&Expr>> {
    match &e.kind {
        ExprKind::Binary(op, x, y) if is_integer_operator(*op) => Some(vec![&**x, &**y]),
        ExprKind::Unary(UnaryOp::Not, x) => Some(vec![&**x]),
        _ => None,
    }
}

/// The error of an operation of the type named `ty` that would panic.
fn describe(fault: Fault, ty: &str, int: IntType) -> String {
    let (low, high) = int.range();
    let a = if low < 0 { "an" } else { "a" };
    match fault {
        Fault::Overflow(Some(n)) if n > high => {
            format!("this is {n}, and {a} `{ty}` holds at most {high}")
        }
        Fault::Overflow(Some(n)) => format!("this is {n}, and {a} `{ty}` holds at least {low}"),
        Fault::Overflow(None) => format!("this overflows `{ty}`"),
        Fault::DivideByZero => "this divides by zero".to_owned(),
        Fault::ShiftAmount(n) => {
            let most = int.bits() - 1;
            format!("this shifts {a} `{ty}` by {n}, and it shifts by 0 to {most}")
        }
    }
}

struct Compute<'a> {
    db: &'a dyn Db,
    program: Program,
}

impl Compute<'_> {
    /// Computes the operations of a constant's value. A unary `-` that is in no operand keeps
    /// its panic for the constant's first use (declarations.constant-evaluation).
    fn each(&self, e: &Expr) -> Result<(), Stop> {
        match &e.kind {
            _ if e.ty.integer_name().is_some() && operands(e).is_some() => match self.operand(e) {
                Ok(_) | Err(Stop::Reported) => Ok(()),
                Err(stop) => Err(stop),
            },
            ExprKind::Unary(_, x) => self.each(x),
            ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::Construct(_, _, es) => {
                es.iter().try_for_each(|e| self.each(e))
            }
            ExprKind::Record(_, _, fields) => fields.iter().try_for_each(|(_, e)| self.each(e)),
            _ => Ok(()),
        }
    }

    /// The value of an integer operator or of its operand.
    fn operand(&self, e: &Expr) -> Result<i128, Stop> {
        let ty = e.ty.integer_name().ok_or(Stop::Reported)?;
        let int = IntType::of(ty).ok_or(Stop::Reported)?;
        let checked =
            |n: Result<i128, Fault>| n.map_err(|fault| Stop::Error(e.at, describe(fault, ty, int)));
        match &e.kind {
            ExprKind::Int(text) => int_literal(text, false).ok_or(Stop::Reported),
            ExprKind::Unary(UnaryOp::Neg, x) => checked(int.negated(self.operand(x)?)),
            ExprKind::Unary(UnaryOp::Not, x) => Ok(int.complement(self.operand(x)?)),
            ExprKind::Binary(op, left, right) => {
                let (left, right) = (self.operand(left)?, self.operand(right)?);
                checked(int.operate(*op, left, right).ok_or(Stop::Reported)?)
            }
            ExprKind::Constant(item) => self.named(e, Constant::Global(item.clone())),
            ExprKind::MemberConstant(owner, name, _) => {
                self.named(e, Constant::Member(owner.clone(), *name))
            }
            ExprKind::Call(Callee::TraitMethod(of, name, Ty::Con(owner, _)), ..) => self.named(
                e,
                Constant::OfImpl {
                    of: of.clone(),
                    owner: owner.clone(),
                    name: *name,
                },
            ),
            _ => Err(Stop::Reported),
        }
    }

    /// The value of a constant that an operand names.
    fn named(&self, e: &Expr, constant: Constant) -> Result<i128, Stop> {
        match expanded_value(self.db, self.program, constant) {
            ConstValue::Value(_, Value::Int(n)) => Ok(*n),
            ConstValue::Panics(_) => Err(Stop::Error(
                e.at,
                "computing this constant panics, as a unary `-` that overflows does, so this \
                 operand has no value"
                    .to_owned(),
            )),
            ConstValue::Value(..)
            | ConstValue::OtherType(_)
            | ConstValue::Written(_)
            | ConstValue::Unknown => Err(Stop::Reported),
        }
    }
}
