//! Which constant a path names, and where its value is written, read from the scopes and the
//! syntax of modules alone, since the types that name constants are resolved before any impl is.

use std::collections::BTreeSet;
use std::sync::Arc;

use stilt_db::{Db, Program};

use super::Constant;
use super::parts::{Declared, ModuleConstants, module_constants};
use crate::hir::{Item, Name};
use crate::scope::{Kind, Namespace, PRELUDE, Scope, Value, def_map, is_primitive, module_scope};

/// A constant's declaration, the module whose scope its value is read in, and the type that
/// `Self` is there.
pub(super) struct Source {
    pub(super) declared: Arc<Declared>,
    pub(super) home: Name,
    pub(super) owner: Option<Item>,
}

/// What a name means on a type, as `T.NAME`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Named {
    /// A constant.
    One(Constant),
    /// A constant of an inherent impl that only its own module sees (program.visibility).
    Private(Constant),
    /// Constants of several traits in scope (traits.shared-member-names).
    Several,
    /// No constant.
    Missing,
}

fn constants<'db>(db: &'db dyn Db, program: Program, module: &str) -> Option<&'db ModuleConstants> {
    let module = def_map(db, program).module(module)?;
    Some(module_constants(db, program, module.file))
}

fn scope_of<'db>(db: &'db dyn Db, program: Program, module: &str) -> Option<&'db Scope> {
    let module = def_map(db, program).module(module)?;
    Some(&module_scope(db, program, module.file).scope)
}

/// Where a constant's value is written, if it has one.
pub(super) fn source(db: &dyn Db, program: Program, constant: Constant) -> Option<Source> {
    match constant {
        Constant::Global(item) => Some(Source {
            declared: constants(db, program, &item.home)?
                .own
                .get(&item.name)?
                .clone(),
            home: item.home,
            owner: None,
        }),
        Constant::Member(owner, name) => {
            let members = constants(db, program, &owner.home)?
                .members
                .get(&owner.name)?;
            Some(Source {
                declared: members.get(&name)?.clone(),
                home: owner.home,
                owner: Some(owner),
            })
        }
        Constant::OfImpl { of, owner, name } => {
            let given = implementing(db, program, &of, &owner)
                .find_map(|(home, given)| Some((home, given.get(&name)?.clone())));
            let (home, declared) = match given {
                Some(given) => given,
                None => {
                    let of_trait = constants(db, program, &of.home)?.traits.get(&of.name)?;
                    (of.home, of_trait.get(&name)?.clone()?)
                }
            };
            Some(Source {
                declared,
                home,
                owner: Some(owner),
            })
        }
    }
}

/// The impls of the trait `of` for the type `owner`, each with its module: an impl is in the
/// module of its trait or of its type (traits.orphan-rule).
fn implementing<'db>(
    db: &'db dyn Db,
    program: Program,
    of: &Item,
    owner: &Item,
) -> impl Iterator<Item = (Name, &'db super::parts::Constants)> {
    let homes = BTreeSet::from([of.home, owner.home]);
    let (of, owner) = (of.clone(), owner.clone());
    homes.into_iter().flat_map(move |home| {
        let impls = constants(db, program, &home).map_or(&[][..], |c| &c.impls);
        let (of, owner) = (of.clone(), owner.clone());
        impls.iter().filter_map(move |i| {
            let is = |path: &[Name], kind: Kind, item: &Item| {
                path.last() == Some(&item.name)
                    && item_named(db, program, home, path, kind).as_ref() == Some(item)
            };
            (is(&i.of, Kind::Trait, &of) && is(&i.for_type, Kind::Type, &owner))
                .then_some((home, &i.given))
        })
    })
}

/// The constant `name` of the type `owner`, named in the module `home`: one of an inherent impl
/// (declarations.impl-constants), or the one that the traits in scope there give the type
/// (traits.functions-without-self). What other modules keep private comes after the rest
/// (traits.private-traits).
#[must_use]
pub fn member_constant(
    db: &dyn Db,
    program: Program,
    home: Name,
    owner: &Item,
    name: Name,
) -> Named {
    let inherent = constants(db, program, &owner.home)
        .and_then(|c| c.members.get(&owner.name)?.get(&name))
        .map(|declared| (declared, Constant::Member(owner.clone(), name)));
    let hidden = match inherent {
        Some((declared, constant)) if declared.is_pub || home == owner.home => {
            return Named::One(constant);
        }
        Some((_, constant)) => Named::Private(constant),
        None => Named::Missing,
    };
    let of_traits = |seen| of_traits(db, program, (home, seen), owner, name);
    match (of_traits(true), hidden) {
        (Named::Missing, Named::Missing) => of_traits(false),
        (Named::Missing, hidden) => hidden,
        (found, _) => found,
    }
}

/// The constant `name` that the traits in scope in the module `home` give the type `owner`
/// (traits.traits-in-scope): those that the module sees if `seen`, and otherwise the others.
fn of_traits(
    db: &dyn Db,
    program: Program,
    (home, seen): (Name, bool),
    owner: &Item,
    name: Name,
) -> Named {
    let mut modules = BTreeSet::from([Name::from(PRELUDE), home]);
    if let Some(scope) = scope_of(db, program, &home) {
        modules.extend(scope.values.values().filter_map(|v| match v {
            Value::Import(m) => Some(*m),
            _ => None,
        }));
    }
    let mut found = Named::Missing;
    for module in modules {
        let traits = constants(db, program, &module)
            .into_iter()
            .flat_map(|c| &c.traits);
        for (of, _) in traits.filter(|(_, declared)| declared.contains_key(&name)) {
            let public = scope_of(db, program, &module)
                .and_then(|s| s.find(Namespace::Types, of))
                .is_some_and(|e| e.is_pub);
            let of = Item {
                home: module,
                name: *of,
            };
            if (public || module == home) != seen
                || implementing(db, program, &of, owner).next().is_none()
            {
                continue;
            }
            if found != Named::Missing {
                return Named::Several;
            }
            let owner = owner.clone();
            found = Named::One(Constant::OfImpl { of, owner, name });
        }
    }
    found
}

/// The constant that a path names in the module `home`, where `Self` is `owner`: `C`, `m.C`, or
/// a constant of a type, `T.C`.
pub(super) fn named(
    db: &dyn Db,
    program: Program,
    (home, owner): (Name, Option<&Item>),
    path: &[Name],
) -> Option<Constant> {
    let (last, front) = path.split_last()?;
    let ty = match front {
        [own] if &**own == "Self" => owner.cloned(),
        _ => item_named(db, program, home, front, Kind::Type),
    };
    if let Some(ty) = ty {
        return match member_constant(db, program, home, &ty, *last) {
            Named::One(constant) => Some(constant),
            Named::Private(_) | Named::Several | Named::Missing => None,
        };
    }
    item_named(db, program, home, path, Kind::Const).map(Constant::Global)
}

/// Whether a path names a type in the module `home`.
pub(super) fn names_type(db: &dyn Db, program: Program, home: Name, path: &[Name]) -> bool {
    item_named(db, program, home, path, Kind::Type).is_some()
}

/// The item of the kind `kind` that a path names in the module `home`, a name of the prelude
/// included, passing over what other modules keep private (program.visibility).
fn item_named(
    db: &dyn Db,
    program: Program,
    home: Name,
    path: &[Name],
    kind: Kind,
) -> Option<Item> {
    let (last, front) = path.split_last()?;
    let namespace = if kind == Kind::Const {
        Namespace::Values
    } else {
        Namespace::Types
    };
    let mut module = home.to_string();
    for (i, segment) in front.iter().enumerate() {
        let imported = scope_of(db, program, &module).and_then(|s| s.values.get(segment));
        module = match imported {
            Some(Value::Import(m)) if i == 0 => m.to_string(),
            _ => format!("{module}.{segment}"),
        };
    }
    let declares = |module: &str| {
        scope_of(db, program, module)
            .and_then(|s| s.find(namespace, last))
            .is_some_and(|e| e.kind == kind && (e.is_pub || module == &*home))
    };
    let of_prelude =
        front.is_empty() && (declares(PRELUDE) || kind == Kind::Type && is_primitive(last));
    let found = if declares(&module) {
        Name::from(module.as_str())
    } else if of_prelude {
        Name::from(PRELUDE)
    } else {
        return None;
    };
    Some(Item {
        home: found,
        name: *last,
    })
}
