//! The constructors that build the values of a type, the types of their fields, and whether a
//! type has values at all (patterns.types-without-values).

use std::collections::HashSet;

use stilt_hir::decls::{Lookup, TypeDefInfo, TypeInfo};
use stilt_hir::hir::{self, GenericId, Item, Name, sorted_fields};

use super::Ctor;
use crate::params::BoundArg;
use crate::ty::{SHAPE_CASES, Ty, case_payload, instantiate, is_meta, meta_item};

/// What the check knows of types: the declarations, and the arguments that the bounds of the
/// body's type parameters give, of which a record bound's are the types of the fields it names.
#[derive(Clone, Copy)]
pub(crate) struct Types<'a> {
    pub(crate) decls: &'a dyn Lookup,
    pub(crate) bounds: &'a [BoundArg],
    /// The module of the body, whose own records a witness names.
    pub(crate) module: &'a str,
}

impl Types<'_> {
    /// The fields that the record bounds of a type parameter name, with their types, in
    /// alphabetical order (records.bound-fields), or none if `ty` has no such bound. Two bounds
    /// that name one field give it the same type, or no type meets both.
    pub(super) fn bound_fields(self, ty: &Ty) -> Vec<(Name, Ty)> {
        let named = self
            .bounds
            .iter()
            .filter(|(t, bound, _)| t == ty && bound.is_record_bound())
            .flat_map(|(_, bound, types)| bound.record_fields().into_iter().zip(types.clone()))
            .collect();
        let mut fields = sorted_fields(named);
        fields.dedup_by(|a, b| a.0 == b.0);
        fields
    }

    /// The constructor of a record type: a declared or anonymous record's, or that of the records
    /// a type parameter with a record bound stands for, whose fields are those the bound names,
    /// since a pattern can name no other (records.anonymous-patterns).
    pub(super) fn record_ctor(self, ty: &Ty) -> Option<(Item, Vec<Name>)> {
        match ty {
            Ty::Con(item, _) => Some((item.clone(), record_fields(self.decls, item))),
            Ty::Param(_) => {
                let names: Vec<Name> = self.bound_fields(ty).into_iter().map(|(n, _)| n).collect();
                (!names.is_empty()).then(|| (Item::record_bound(&names), names))
            }
            _ => None,
        }
    }
}

/// A type with an error, or one that inference left open because it met an error: only such
/// variables are left in a body without errors.
pub(super) fn is_error(ty: &Ty) -> bool {
    matches!(ty, Ty::Error | Ty::Var(_))
}

/// Whether a type is a list, whose values the algorithm splits by length.
pub(super) fn is_list(ty: &Ty) -> bool {
    ty.is_prelude("List")
}

/// The size of an array type whose size is a value of 0 or more (generics.array-exhaustiveness).
pub(super) fn array_size(ty: &Ty) -> Option<usize> {
    match ty.arrayed() {
        Some((_, Ty::Value(hir::Value::Int(k)))) => usize::try_from(*k).ok(),
        _ => None,
    }
}

/// The fields of a record type, in declaration order, or none if the type isn't a record.
fn record_fields(decls: &dyn Lookup, item: &Item) -> Vec<Name> {
    match decls.type_info(item).map(|info| &info.def) {
        Some(TypeDefInfo::Record(fields)) => fields.iter().map(|(f, _)| *f).collect(),
        _ => Vec::new(),
    }
}

/// The types of a constructor's fields, for a value of type `ty`.
pub(super) fn field_types(cx: Types<'_>, ty: &Ty, ctor: &Ctor) -> Vec<Ty> {
    match (ctor, ty) {
        // A case of a shape has one payload, an accessor of a native type, whose fresh types
        // matter to no pattern (meta.shape-accessors).
        (Ctor::Variant(v), Ty::Con(owner, args)) if is_meta(owner, "Shape") && args.len() == 1 => {
            case_payload(&v.name, &args[0], &mut |_| Ty::Error)
                .into_iter()
                .collect()
        }
        (Ctor::Variant(v), Ty::Con(owner, args)) => {
            match (cx.decls.variant(v), cx.decls.type_info(owner)) {
                (Some(variant), Some(info)) => variant
                    .payload
                    .iter()
                    .map(|t| instantiate(t, &info.params, args))
                    .collect(),
                _ => Vec::new(),
            }
        }
        (Ctor::Tuple(_), Ty::Tuple(ts)) => ts.clone(),
        // An array is matched as a tuple of its size (generics.array-patterns).
        (Ctor::Array(n), Ty::Con(..)) if ty.arrayed().is_some() => {
            vec![ty.arrayed().map_or(Ty::Error, |(elem, _)| elem.clone()); *n]
        }
        (Ctor::Record(item, fields), Ty::Con(_, args)) => match cx.decls.type_info(item) {
            Some(
                info @ TypeInfo {
                    def: TypeDefInfo::Record(declared),
                    ..
                },
            ) => fields
                .iter()
                // The fields are the record's own, so each is found.
                .filter_map(|f| declared.iter().find(|(d, _)| d == f))
                .map(|(_, t)| instantiate(t, &info.params, args))
                .collect(),
            _ => Vec::new(),
        },
        (Ctor::Record(..), Ty::Param(_)) => {
            let fields = cx.bound_fields(ty);
            fields.into_iter().map(|(_, t)| t).collect()
        }
        (Ctor::Len(n) | Ctor::AtLeast(n), Ty::Con(_, args)) if args.len() == 1 => {
            vec![args[0].clone(); *n]
        }
        _ => Vec::new(),
    }
}

/// The number of a constructor's fields, for a value of type `ty`.
pub(super) fn arity(cx: Types<'_>, ty: &Ty, ctor: &Ctor) -> usize {
    field_types(cx, ty, ctor).len()
}

/// The constructors that build the values of a type, when they are finitely many, in
/// declaration order. Lists are split by length separately.
pub(super) fn all_ctors(cx: Types<'_>, ty: &Ty) -> Option<Vec<Ctor>> {
    let live = |ctors: Vec<Ctor>| -> Vec<Ctor> {
        ctors
            .into_iter()
            .filter(|c| field_types(cx, ty, c).iter().all(|t| inhabited(cx, t)))
            .collect()
    };
    match ty {
        // A tuple whose arity isn't known has no constructor a pattern could name
        // (variadics.pack-tuples).
        Ty::Tuple(_) if ty.is_pack_tuple() => None,
        Ty::Tuple(ts) => Some(live(vec![Ctor::Tuple(ts.len())])),
        _ if ty.is_prelude("bool") => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
        _ if ty.is_prelude("Never") => Some(Vec::new()),
        // An array is one tuple of its size, and one of a negative size has no values
        // (generics.array-sizes and generics.array-patterns).
        Ty::Con(..) if ty.arrayed().is_some() => match ty.arrayed() {
            Some((_, Ty::Value(hir::Value::Int(k)))) if *k < 0 => Some(Vec::new()),
            _ => array_size(ty).map(|k| live(vec![Ctor::Array(k)])),
        },
        // The cases of a shape, a native variant type (meta.std-meta and meta.shapes).
        Ty::Con(item, _) if is_meta(item, "Shape") => Some(
            SHAPE_CASES
                .iter()
                .map(|case| Ctor::Variant(meta_item(case)))
                .collect(),
        ),
        Ty::Con(item, _) => match cx.decls.type_info(item).map(|info| &info.def) {
            Some(TypeDefInfo::Variants(vs)) => Some(live(
                vs.iter()
                    .map(|(name, _)| {
                        Ctor::Variant(Item {
                            home: item.home,
                            name: *name,
                        })
                    })
                    .collect(),
            )),
            Some(TypeDefInfo::Record(fields)) => Some(live(vec![Ctor::Record(
                item.clone(),
                fields.iter().map(|(f, _)| *f).collect(),
            )])),
            Some(TypeDefInfo::Builtin) | None => None,
        },
        Ty::Param(_) => cx
            .record_ctor(ty)
            .map(|(item, fields)| live(vec![Ctor::Record(item, fields)])),
        Ty::Handler(_)
        | Ty::SelfTy
        | Ty::App(..)
        | Ty::Fn(_)
        | Ty::Spread(_)
        | Ty::Var(_)
        | Ty::Value(_)
        | Ty::Error => None,
    }
}

/// The types that [`inhabited`] has met, and those it has shown to have values: a declared type
/// with arguments that stand for its own ([`Inhabited::standing`]), or a type parameter.
struct Inhabited<'a> {
    cx: Types<'a>,
    met: HashSet<Ty>,
    shown: HashSet<Ty>,
}

/// patterns.algorithm, as patterns.types-without-values states it: the types that have values are
/// the smallest set such that a type has values when one of its constructors has fields whose types
/// all have values. Whether a declared type has values depends only on its value arguments and on
/// which of its other arguments have values, so the set is built over a type constructor and that
/// choice, which are finitely many: each type met is tried with `()` or `Never` for an argument,
/// until no try adds a type. The order in which a round tries them changes only the rounds it
/// takes: a type is shown only when it has values, and the last round leaves unshown only types
/// that need one another to have values.
fn inhabited(cx: Types<'_>, ty: &Ty) -> bool {
    let mut state = Inhabited {
        cx,
        met: HashSet::new(),
        shown: HashSet::new(),
    };
    loop {
        let size = (state.met.len(), state.shown.len());
        let answer = state.has_values(ty);
        let met: Vec<Ty> = state.met.iter().cloned().collect();
        for t in met {
            if state.builds(&t) {
                state.shown.insert(t);
            }
        }
        if (state.met.len(), state.shown.len()) == size {
            return answer;
        }
    }
}

impl Inhabited<'_> {
    /// Whether a type has values, as far as the types shown so far tell, meeting every type it
    /// reads.
    fn has_values(&mut self, ty: &Ty) -> bool {
        match ty {
            _ if ty.is_prelude("Never") => false,
            Ty::Tuple(ts) => ts.iter().all(|t| self.has_values(t)),
            Ty::Con(..) if let Some((elem, size)) = ty.arrayed() => match size {
                Ty::Value(hir::Value::Int(k)) if *k <= 0 => *k == 0,
                Ty::Value(_) => self.has_values(elem),
                // A size that isn't known here may be 0.
                _ => true,
            },
            Ty::Con(item, args) => match self.cx.decls.type_info(item).map(|info| &info.def) {
                Some(TypeDefInfo::Variants(_) | TypeDefInfo::Record(_)) => {
                    let args = args.iter().map(|t| self.standing(t)).collect();
                    self.meet(Ty::Con(item.clone(), args))
                }
                Some(TypeDefInfo::Builtin) | None => true,
            },
            Ty::Param(_) if self.cx.record_ctor(ty).is_some() => self.meet(ty.clone()),
            Ty::Param(_)
            | Ty::Handler(_)
            | Ty::SelfTy
            | Ty::App(..)
            | Ty::Fn(_)
            | Ty::Spread(_)
            | Ty::Var(_)
            | Ty::Value(_)
            | Ty::Error => true,
        }
    }

    /// Meets a type, and tells whether it is shown to have values so far.
    fn meet(&mut self, ty: Ty) -> bool {
        let shown = self.shown.contains(&ty);
        self.met.insert(ty);
        shown
    }

    /// What stands for an argument of a declared type: a value itself, which an array's size may
    /// be, and `()` or `Never` for a type, by whether it has values.
    fn standing(&mut self, arg: &Ty) -> Ty {
        match arg {
            Ty::Value(_) => arg.clone(),
            _ if self.has_values(arg) => Ty::unit(),
            _ => Ty::never(),
        }
    }

    /// Whether one of the constructors of a type met has fields whose types all have values.
    fn builds(&mut self, ty: &Ty) -> bool {
        let Ty::Con(item, args) = ty else {
            let fields = self.cx.bound_fields(ty);
            return fields.iter().all(|(_, t)| self.has_values(t));
        };
        let decls = self.cx.decls;
        let Some(info) = decls.type_info(item) else {
            return true;
        };
        match &info.def {
            TypeDefInfo::Variants(vs) => vs
                .iter()
                .any(|(_, payload)| self.all_have_values(&info.params, args, payload)),
            TypeDefInfo::Record(fields) => {
                self.all_have_values(&info.params, args, fields.iter().map(|(_, t)| t))
            }
            TypeDefInfo::Builtin => true,
        }
    }

    /// Whether the field types `ts`, with `params` replaced by `args`, all have values.
    fn all_have_values<'t>(
        &mut self,
        params: &[GenericId],
        args: &[Ty],
        ts: impl IntoIterator<Item = &'t hir::Ty>,
    ) -> bool {
        ts.into_iter()
            .all(|t| self.has_values(&instantiate(t, params, args)))
    }
}
