//! The values of constants that macros write, in whole or in part. An operand of an integer
//! operator may name one (declarations.constant-arithmetic), and type checking computes it from
//! the constant's resolved body, where every macro's use is expanded.

use stilt_db::{Db, Program};

use super::find::{Named, Source, member_constant, source};
use super::parts::Part;
use super::{ConstValue, Constant, Eval, const_value, int_literal, no_value};
use crate::hir::{
    BodyIndex, BodyValue, DeclKind, Expr, ExprKind, ItemHir, MemberKind, MemberOwner, TraitRef, Ty,
    UnaryOp,
};
use crate::lower::resolve_module;
use crate::scope::def_map;

/// The value of a constant, what macros write in it included.
// Salsa takes a query's key by value.
#[allow(clippy::needless_pass_by_value)]
#[salsa::tracked(cycle_result = no_value)]
pub fn expanded_value(db: &dyn Db, program: Program, constant: Constant) -> ConstValue {
    let ty = match const_value(db, program, constant.clone()) {
        ConstValue::Written(ty) => *ty,
        known => return known.clone(),
    };
    let Some(source) = source(db, program, constant.clone()) else {
        return ConstValue::Unknown;
    };
    let Some(value) = resolved(db, program, &constant, &source) else {
        return ConstValue::Unknown;
    };
    let value = part(db, program, &source, value);
    let eval = Eval {
        db,
        program,
        source,
        expanded: true,
    };
    eval.computed(ty, &value)
}

/// The resolved value of a constant, in the module where it is written.
fn resolved<'db>(
    db: &'db dyn Db,
    program: Program,
    constant: &Constant,
    source: &Source,
) -> Option<&'db Expr> {
    let file = def_map(db, program).module(&source.home)?.file;
    let resolution = resolve_module(db, program, file);
    let mut default = None;
    let mut found = None;
    for item in &resolution.module.items {
        let given = match item {
            ItemHir::Decl(decl) => match (&decl.kind, constant) {
                (DeclKind::Const(c), Constant::Global(item)) if c.name == item.name => {
                    Some(c.value)
                }
                (DeclKind::Trait(t), Constant::OfImpl { of, name, .. })
                    if t.name == of.name && source.home == of.home =>
                {
                    default = t.members.iter().find_map(|m| match &m.kind {
                        MemberKind::TraitConst(n, _, body) if n == name => *body,
                        _ => None,
                    });
                    None
                }
                _ => None,
            },
            ItemHir::Impl(block) => {
                let (owner, name) = match (constant, &block.trait_ref) {
                    (Constant::Member(owner, name), None) => (owner, name),
                    (Constant::OfImpl { of, owner, name }, Some(TraitRef::Trait(t, _)))
                        if t == of =>
                    {
                        (owner, name)
                    }
                    _ => continue,
                };
                if !matches!(&block.self_ty, Ty::Con(item, _) if item == owner) {
                    continue;
                }
                block.members.iter().find_map(|m| match &m.kind {
                    MemberKind::Const(c) if c.name == *name => Some(c.value),
                    _ => None,
                })
            }
            ItemHir::Use => None,
        };
        found = found.or(given);
    }
    let BodyIndex(index) = found.or(default)?;
    match &resolution.bodies[index as usize].value {
        BodyValue::Expr(e) => Some(e),
        _ => None,
    }
}

/// What computing a resolved value reads of it.
fn part(db: &dyn Db, program: Program, source: &Source, e: &Expr) -> Part {
    let part = |e: &Expr| part(db, program, source, e);
    let literal = |text: &str, negative| int_literal(text, negative).map_or(Part::Other, Part::Int);
    match &e.kind {
        ExprKind::Int(text) => literal(text, false),
        ExprKind::Bool(b) => Part::Bool(*b),
        ExprKind::Unary(UnaryOp::Neg, x) => match &x.kind {
            ExprKind::Int(text) => literal(text, true),
            _ => Part::Neg(Box::new(part(x))),
        },
        ExprKind::Unary(UnaryOp::Not, x) => Part::Not(Box::new(part(x))),
        ExprKind::Binary(op, x, y) => Part::Binary(*op, Box::new((part(x), part(y)))),
        ExprKind::Const(item) => Part::Constant(Constant::Global(item.clone())),
        ExprKind::Member(MemberOwner::Type(ty), name) => {
            let owner = match &ty.ty {
                Ty::Con(item, _) => item,
                Ty::SelfTy => match &source.owner {
                    Some(owner) => owner,
                    None => return Part::Other,
                },
                _ => return Part::Other,
            };
            match member_constant(db, program, source.home, owner, name.name) {
                // A name that a macro writes sees its module's private items (macros.hygiene).
                Named::One(constant) | Named::Private(constant) => Part::Constant(constant),
                Named::Several | Named::Missing => Part::Other,
            }
        }
        _ => Part::Other,
    }
}
