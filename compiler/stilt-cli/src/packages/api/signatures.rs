//! The signatures of an API's entries, written so that they don't depend on the names of generics
//! and parameters: each generic by its place (versions.api).

use stilt_hir::decls::{BoundArgs, Bounds, EffectInfo, FnSig, MemberKindInfo};
use stilt_hir::hir::{EffectInst, FnTy, GenericId, Row, TraitRef, Ty};

/// An effect's type parameters and its operations, in order, each with its parameters, result
/// and row: a handler implements every operation, so adding one breaks the handlers of other
/// packages as changing one breaks their performances (handlers.declaring-effect and
/// handlers.handler-literals).
pub(super) fn effect_shape(e: &EffectInfo) -> String {
    let ops = list(e.ops.iter().map(|o| {
        let params = list(
            o.params
                .iter()
                .map(|(mode, t)| format!("{mode:?} {}", ty(t))),
        );
        format!("{}({params}) -> {} / {}", o.name, ty(&o.ret), row(&o.row))
    }));
    format!("effect <{}> {{{ops}}}", e.params.len())
}

pub(super) fn list(items: impl Iterator<Item = String>) -> String {
    items.collect::<Vec<_>>().join(", ")
}

/// The type parameters of a signature or an impl, each with the traits that bound it, then the types
/// of the value parameters among them, and the arguments that the bounds give traits.
pub(super) fn bounds(params: &Bounds, values: &[(GenericId, Ty)], args: &[BoundArgs]) -> String {
    let traits = list(params.iter().map(|(g, traits)| {
        format!(
            "{}: {}",
            g.index,
            list(traits.iter().map(|t| format!("{}.{}", t.home, t.name)))
        )
    }));
    let values = values
        .iter()
        .map(|(g, t)| format!(", {}: {}", g.index, ty(t)));
    let args = args.iter().map(|a| {
        let (home, name) = (&a.trait_item.home, &a.trait_item.name);
        let args = list(a.args.iter().map(ty));
        format!(", {}: {home}.{name}<{args}>", a.param.index)
    });
    format!("{traits}{}", values.chain(args).collect::<String>())
}

/// A member of a type or a trait: what it is, since a function is called on a value only when it
/// takes `self`, and its signature.
pub(super) fn member(kind: MemberKindInfo, s: &FnSig) -> String {
    let kind = match kind {
        MemberKindInfo::Method(_) => "method",
        MemberKindInfo::Function => "function",
        MemberKindInfo::Constant => "constant",
    };
    format!("{kind} {}", sig(s))
}

/// A signature, without the names of its generics and parameters: each generic by its place.
pub(super) fn sig(s: &FnSig) -> String {
    let bounds = bounds(&s.type_params, &s.values, &s.bound_args);
    let params = list(s.params.iter().zip(&s.passing).map(|((mode, t), passing)| {
        let escaping = if *passing { "" } else { "escaping " };
        format!("{escaping}{mode:?} {}", ty(t))
    }));
    // A projection's result is written `inout T`, which changes what type-checks at its callers
    // (projections.declaring-projection), and a foreign function's calls stand only in `unsafe`
    // blocks (c.unsafe-operations and c.unsafe-in-api).
    let inout = if s.projection { "inout " } else { "" };
    let foreign = if s.foreign { "extern " } else { "" };
    format!(
        "{foreign}<{bounds}; {}> ({params}) -> {inout}{} / {}",
        s.row_params.len(),
        ty(&s.ret),
        row(&s.row)
    )
}

fn row(r: &Row) -> String {
    let mut parts = Vec::new();
    if r.io {
        parts.push("io".to_owned());
    }
    if let Some(e) = &r.raise {
        parts.push(format!("raise<{}>", ty(e)));
    }
    for e in &r.effects {
        parts.push(effect(e));
    }
    if let Some(v) = &r.var {
        parts.push(format!("'{}", v.index));
    }
    parts.join(" ")
}

pub(super) fn ty(t: &Ty) -> String {
    match t {
        Ty::Con(item, args) if args.is_empty() => format!("{}.{}", item.home, item.name),
        Ty::Con(item, args) => {
            format!("{}.{}<{}>", item.home, item.name, list(args.iter().map(ty)))
        }
        Ty::Param(g) if g.is_poly() => format!("'p{}", g.declared().index - GenericId::POLY),
        Ty::Param(g) => format!("'{}", g.index),
        Ty::SelfTy => "Self".to_owned(),
        Ty::App(head, args) => format!("{}<{}>", ty(head), list(args.iter().map(ty))),
        Ty::Tuple(ts) => format!("({})", list(ts.iter().map(ty))),
        Ty::Fn(f) => fn_ty(f),
        Ty::Spread(p, t) => format!("..'{}:{}", p.index, ty(t)),
        Ty::Handler(h) => {
            let answer = h.answer.as_ref().map(|t| format!(" -> {}", ty(t)));
            let answer = answer.unwrap_or_default();
            format!("handler {}{answer} / {}", effect(&h.effect), row(&h.row))
        }
        Ty::Value(v) => format!("#{v}"),
        Ty::Error => "{error}".to_owned(),
    }
}

/// An effect with its type arguments (handlers.effects-in-rows).
fn effect(e: &EffectInst) -> String {
    let (home, name) = (&e.effect.home, &e.effect.name);
    if e.args.is_empty() {
        format!("{home}.{name}")
    } else {
        format!("{home}.{name}<{}>", list(e.args.iter().map(ty)))
    }
}

fn fn_ty(f: &FnTy) -> String {
    // A polymorphic function type's parameters, with their bounds (polymorphism.function-types).
    let generics = if f.generics.is_empty() {
        String::new()
    } else {
        let each = f.generics.iter().map(|(g, bounds)| {
            let traits = bounds.iter().map(|b| match b {
                TraitRef::Trait(item, args) if args.is_empty() => {
                    format!("{}.{}", item.home, item.name)
                }
                TraitRef::Trait(item, args) => {
                    format!("{}.{}<{}>", item.home, item.name, list(args.iter().map(ty)))
                }
                TraitRef::Error => "{error}".to_owned(),
            });
            format!("{}: {}", ty(&Ty::Param(g.clone())), list(traits))
        });
        format!("<{}>", list(each))
    };
    let params = list(f.params.iter().map(|(m, t)| format!("{m:?} {}", ty(t))));
    let ret = f.ret.as_ref().map_or_else(|| "()".to_owned(), ty);
    // A function type's limits are part of it (versions.limitable-facts).
    let names = f.limits.names();
    let limits = if names.is_empty() {
        String::new()
    } else {
        format!(" without {{{}}}", names.join(", "))
    };
    format!("fn{generics}({params}) -> {ret} / {}{limits}", row(&f.row))
}
