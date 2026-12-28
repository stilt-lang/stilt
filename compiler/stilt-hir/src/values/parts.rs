//! The constants of a module, read from its syntax: each one's type and value, apart from
//! everything else in the file, so that an edit elsewhere leaves them, and what is computed from
//! them, unchanged.

use std::collections::HashMap;
use std::sync::Arc;

use stilt_db::{Db, Program, SourceFile};
use stilt_syntax::SyntaxKind;
use stilt_syntax::ast;
use stilt_syntax::text::number_text;

use super::{Constant, int_literal};
use crate::hir::{BinaryOp, Name};
use crate::items::primitive_name;
use crate::lower::binary_op;

/// A constant's value, as far as computing it reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Part {
    /// An integer literal, with the `-` written directly before it (numbers.negative-literals).
    Int(i128),
    Bool(bool),
    Neg(Box<Part>),
    Not(Box<Part>),
    Binary(BinaryOp, Box<(Part, Part)>),
    /// A path, `a.b.C`.
    Path(Vec<Name>),
    /// A constant, as a resolved value names it.
    Constant(Constant),
    /// A macro's use, which isn't expanded here.
    Macro,
    /// Anything that no integer and no `bool` is computed from.
    Other,
}

/// A constant's declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Declared {
    /// Its type, if it is written as a primitive type's name, and otherwise the empty name.
    pub(super) ty: Name,
    /// The path of its type, if it is a named type's, whatever its arguments.
    pub(super) named: Vec<Name>,
    /// Whether its type and its value are both written.
    pub(super) complete: bool,
    pub(super) value: Part,
    /// Whether it is written `pub`.
    pub(super) is_pub: bool,
}

/// Constants by their names. Of two with one name, the first is the one that names refer to
/// (declarations.unique-names).
pub(super) type Constants = HashMap<Name, Arc<Declared>>;

/// An impl of a trait, with the constants it gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TraitImpl {
    pub(super) of: Vec<Name>,
    pub(super) for_type: Vec<Name>,
    pub(super) given: Constants,
}

/// Every constant that a module declares.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ModuleConstants {
    pub(super) own: Constants,
    /// Those of its inherent impls, by the name of the type.
    pub(super) members: HashMap<Name, Constants>,
    /// The impls of traits, those that give no constant included, since they keep the trait's
    /// defaults.
    pub(super) impls: Vec<TraitImpl>,
    /// The constants that each of its traits declares, with the default if there is one.
    pub(super) traits: HashMap<Name, HashMap<Name, Option<Arc<Declared>>>>,
}

/// The constants that a file's module declares.
#[salsa::tracked(returns(ref))]
pub(super) fn module_constants(
    db: &dyn Db,
    _program: Program,
    file: SourceFile,
) -> ModuleConstants {
    let mut found = ModuleConstants::default();
    for item in stilt_db::parse(db, file).tree().items() {
        match item {
            ast::Item::Const(c) => add(&mut found.own, &c),
            ast::Item::Impl(block) => {
                let mut given = Constants::new();
                for member in block.members() {
                    if let ast::Item::Const(c) = member {
                        add(&mut given, &c);
                    }
                }
                let for_type = type_path(block.self_ty());
                if block.trait_ty().is_some() {
                    found.impls.push(TraitImpl {
                        of: type_path(block.trait_ty()),
                        for_type,
                        given,
                    });
                } else if let [ty] = for_type.as_slice() {
                    let members = found.members.entry(*ty).or_default();
                    for (name, c) in given {
                        members.entry(name).or_insert(c);
                    }
                }
            }
            ast::Item::Trait(t) => {
                let Some(name) = t.name() else { continue };
                let mut declared = HashMap::new();
                for member in t.members() {
                    if let ast::Item::Const(c) = member
                        && let Some(name) = c.name()
                    {
                        let default = c.value().is_some().then(|| Arc::new(declaration(&c)));
                        declared
                            .entry(Name::from(name.text().as_str()))
                            .or_insert(default);
                    }
                }
                found
                    .traits
                    .entry(Name::from(name.text().as_str()))
                    .or_insert(declared);
            }
            _ => {}
        }
    }
    found
}

fn add(constants: &mut Constants, c: &ast::Const) {
    if let Some(name) = c.name() {
        constants
            .entry(Name::from(name.text().as_str()))
            .or_insert_with(|| Arc::new(declaration(c)));
    }
}

fn declaration(c: &ast::Const) -> Declared {
    Declared {
        ty: primitive_name(c.ty()),
        named: type_path(c.ty()),
        complete: c.ty().is_some() && c.value().is_some(),
        value: part(c.value()),
        is_pub: c.is_pub(),
    }
}

/// The path of a named type, whatever its arguments, or no name for any other type.
fn type_path(t: Option<ast::Type>) -> Vec<Name> {
    let path = match t {
        Some(ast::Type::NamedType(n)) => n.path(),
        _ => None,
    };
    path.into_iter()
        .flat_map(|p| p.segments())
        .map(|s| Name::from(s.text()))
        .collect()
}

fn part(e: Option<ast::Expr>) -> Part {
    match e {
        Some(ast::Expr::ParenExpr(p)) => part(p.expr()),
        Some(ast::Expr::Literal(l)) => literal(&l, false),
        Some(ast::Expr::MacroUse(_)) => Part::Macro,
        Some(ast::Expr::PrefixExpr(p)) => match (p.op().map(|t| t.kind()), p.expr()) {
            (Some(SyntaxKind::MINUS), Some(ast::Expr::Literal(l))) => literal(&l, true),
            (Some(SyntaxKind::MINUS), x) => Part::Neg(Box::new(part(x))),
            (Some(SyntaxKind::BANG), x) => Part::Not(Box::new(part(x))),
            _ => Part::Other,
        },
        Some(ast::Expr::BinaryExpr(b)) => match b.op().and_then(|t| binary_op(t.kind())) {
            Some(op) => Part::Binary(op, Box::new((part(b.lhs()), part(b.rhs())))),
            None => Part::Other,
        },
        Some(
            e @ (ast::Expr::NameRef(_) | ast::Expr::SelfTypeExpr(_) | ast::Expr::FieldExpr(_)),
        ) => match segments(&e) {
            Some(path) => Part::Path(path),
            None => Part::Other,
        },
        _ => Part::Other,
    }
}

fn literal(l: &ast::Literal, negative: bool) -> Part {
    match l.token() {
        Some(t) if t.kind() == SyntaxKind::INT => {
            int_literal(&number_text(&t), negative).map_or(Part::Other, Part::Int)
        }
        Some(t) if t.kind() == SyntaxKind::TRUE_KW && !negative => Part::Bool(true),
        Some(t) if t.kind() == SyntaxKind::FALSE_KW && !negative => Part::Bool(false),
        _ => Part::Other,
    }
}

/// The names of a path written as an expression, `a.b.C` or `Self.C`.
fn segments(e: &ast::Expr) -> Option<Vec<Name>> {
    match e {
        ast::Expr::NameRef(n) => Some(vec![Name::from(n.text().as_str())]),
        ast::Expr::SelfTypeExpr(_) => Some(vec![Name::from("Self")]),
        ast::Expr::FieldExpr(f) => {
            let mut path = segments(&f.base()?)?;
            path.push(Name::from(f.member()?.text()));
            Some(path)
        }
        _ => None,
    }
}
