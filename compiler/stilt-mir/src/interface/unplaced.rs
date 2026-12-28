//! Declarations without their places. A generic is known by the place of the declaration that
//! declares it among its module's items, and of a member among its block's, which an edit above it
//! moves. A declaration's generics are its own or its block's, so within one declaration the place
//! tells nothing: whether a member or its block declares the generic does, with its place in the
//! list there. An interface leaves out which declarations are `pub` too: no code relies on who may
//! name what it names.

use stilt_hir::decls::{
    BoundArgs, Bounds, EffectInfo, FnSig, ImplInfo, MemberInfo, TraitInfo, TypeDefInfo, TypeInfo,
};
use stilt_hir::hir::{FnTy, GenericId, Owner, Row, TraitRef, Ty};

pub(super) fn type_info(info: &TypeInfo) -> TypeInfo {
    let mut info = info.clone();
    info.is_pub = false;
    info.params.iter_mut().for_each(generic);
    info.values.iter_mut().for_each(|(_, t)| ty(t));
    match &mut info.def {
        TypeDefInfo::Record(fields) => fields.iter_mut().for_each(|(_, t)| ty(t)),
        TypeDefInfo::Variants(variants) => {
            let payloads = variants.iter_mut().flat_map(|(_, p)| p);
            payloads.for_each(ty);
        }
        TypeDefInfo::Builtin => {}
    }
    info
}

pub(super) fn trait_info(info: &TraitInfo) -> TraitInfo {
    let mut info = info.clone();
    info.is_pub = false;
    info.params.iter_mut().for_each(generic);
    info.methods
        .iter_mut()
        .for_each(|m| signature(&mut m.signature));
    info
}

pub(super) fn effect(info: &EffectInfo) -> EffectInfo {
    let mut info = info.clone();
    info.params.iter_mut().for_each(generic);
    for op in &mut info.ops {
        op.params.iter_mut().for_each(|(_, t)| ty(t));
        ty(&mut op.ret);
        row(&mut op.row);
    }
    info
}

pub(super) fn constant(t: &Ty) -> Ty {
    let mut t = t.clone();
    ty(&mut t);
    t
}

pub(super) fn function(sig: &FnSig) -> FnSig {
    let mut sig = sig.clone();
    signature(&mut sig);
    sig
}

/// A member, whose visibility tells who may name it and nothing of its calls.
pub(super) fn member(info: &MemberInfo) -> MemberInfo {
    let mut info = info.clone();
    info.is_pub = false;
    signature(&mut info.signature);
    bounds(&mut info.impl_generics);
    ty(&mut info.self_ty);
    info
}

/// An impl of a trait without its members, which [`member`] gives.
pub(super) fn header(info: &ImplInfo) -> ImplInfo {
    let mut info = ImplInfo {
        members: Vec::new(),
        ..info.clone()
    };
    info.decl.index = 0;
    bounds(&mut info.generics);
    info.values.iter_mut().for_each(value);
    info.bound_args.iter_mut().for_each(bound_args);
    info.trait_args.iter_mut().for_each(ty);
    ty(&mut info.self_ty);
    info
}

/// Type parameters of one declaration, in their order there.
pub(super) fn generics(mut all: Vec<GenericId>) -> Vec<GenericId> {
    all.iter_mut().for_each(generic);
    all.sort_unstable();
    all
}

fn signature(sig: &mut FnSig) {
    owner(&mut sig.owner);
    bounds(&mut sig.type_params);
    sig.values.iter_mut().for_each(value);
    sig.bound_args.iter_mut().for_each(bound_args);
    sig.row_params.iter_mut().for_each(generic);
    sig.params.iter_mut().for_each(|(_, t)| ty(t));
    ty(&mut sig.ret);
    row(&mut sig.row);
}

fn owner(o: &mut Owner) {
    o.decl.index = 0;
    o.member = o.member.map(|_| 0);
}

fn generic(g: &mut GenericId) {
    owner(&mut g.owner);
}

fn value((g, t): &mut (GenericId, Ty)) {
    generic(g);
    ty(t);
}

fn bounds(all: &mut Bounds) {
    for (g, _) in all {
        generic(g);
    }
}

fn bound_args(b: &mut BoundArgs) {
    generic(&mut b.param);
    b.args.iter_mut().for_each(ty);
}

fn row(r: &mut Row) {
    if let Some(t) = &mut r.raise {
        ty(t);
    }
    r.var.iter_mut().for_each(generic);
    let args = r.effects.iter_mut().flat_map(|e| &mut e.args);
    args.for_each(ty);
}

fn ty(t: &mut Ty) {
    match t {
        Ty::Con(_, ts) | Ty::Tuple(ts) => ts.iter_mut().for_each(ty),
        Ty::Param(g) => generic(g),
        Ty::App(head, ts) => {
            ty(head);
            ts.iter_mut().for_each(ty);
        }
        Ty::Fn(f) => function_type(f),
        Ty::Handler(h) => {
            h.effect.args.iter_mut().for_each(ty);
            h.answer.iter_mut().for_each(ty);
            row(&mut h.row);
        }
        Ty::Spread(g, elem) => {
            generic(g);
            ty(elem);
        }
        Ty::SelfTy | Ty::Value(_) | Ty::Error => {}
    }
}

fn function_type(f: &mut FnTy) {
    for (g, traits) in &mut f.generics {
        generic(g);
        for t in traits {
            if let TraitRef::Trait(_, args) = t {
                args.iter_mut().for_each(ty);
            }
        }
    }
    f.params.iter_mut().for_each(|(_, t)| ty(t));
    f.ret.iter_mut().for_each(ty);
    row(&mut f.row);
}
