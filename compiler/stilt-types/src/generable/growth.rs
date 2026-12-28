//! Whether a type holds infinitely many types (tests.growth-test), decided without expanding any
//! of them, and which declarations make it so, whose types have no shape for a function that
//! reflects on their parts (meta.types-without-shape). The nodes are the type parameters of the
//! declarations that the type holds; an edge from `D.p` to `E.j` says that a field or payload of
//! `D` holds `E` with an argument `j` in which `p` occurs, and it grows when `p` occurs strictly
//! inside that argument. What an argument is written with is held only where the declaration that
//! takes it holds its parameter, so `Tag<D<T>>` holds no `D` with `type Tag<T> = | Tag`. The type
//! holds infinitely many types exactly when a cycle has a growing edge. The reference interpreter's
//! `Prop_growth` makes the same test.

use std::collections::{HashMap, HashSet};

use stilt_hir::decls::{Lookup, TypeDefInfo};
use stilt_hir::hir::{GenericId, Item};

use crate::ty::Ty;

/// A type parameter of a declaration, by the declaration and the parameter's place.
type Node = (Item, usize);

/// An edge, and whether it grows.
type Edge = (Node, Node, bool);

/// Whether the types that `roots` hold are infinitely many.
pub(super) fn infinite(decls: &dyn Lookup, roots: &[Ty]) -> bool {
    let mut walk = Walk::new(decls, &|_| false, roots);
    for root in roots {
        walk.holds(root, None);
    }
    let edges = walk.edges();
    let next = successors(&edges);
    edges
        .iter()
        .any(|(from, to, grows)| *grows && reached(&next, to).contains(from))
}

/// Whether a declaration grows as it holds itself: one of its parameters is on a cycle with a
/// growing edge. It then holds itself at larger arguments, without end. A declaration whose type
/// at its own parameters is `shut` holds nothing.
#[must_use]
pub fn grows(decls: &dyn Lookup, shut: &dyn Fn(&Ty) -> bool, item: &Item) -> bool {
    let params = decls.type_info(item).map_or(0, |i| i.params.len());
    if params == 0 {
        return false;
    }
    let mut walk = Walk::new(decls, shut, &[Ty::Con(item.clone(), Vec::new())]);
    walk.seen.insert(item.clone());
    walk.queue.push(item.clone());
    let edges = walk.edges();
    let next = successors(&edges);
    (0..params).any(|i| {
        let own = (item.clone(), i);
        let from_own = reached(&next, &own);
        edges.iter().any(|(from, to, grows)| {
            *grows && from_own.contains(from) && reached(&next, to).contains(&own)
        })
    })
}

struct Walk<'a> {
    decls: &'a dyn Lookup,
    shut: &'a dyn Fn(&Ty) -> bool,
    /// The parameters that their declarations hold.
    kept: HashSet<Node>,
    seen: HashSet<Item>,
    queue: Vec<Item>,
    edges: Vec<Edge>,
}

impl<'a> Walk<'a> {
    /// A walk of the types that `roots` hold.
    fn new(decls: &'a dyn Lookup, shut: &'a dyn Fn(&Ty) -> bool, roots: &[Ty]) -> Self {
        Self {
            decls,
            shut,
            kept: kept(decls, shut, roots),
            seen: HashSet::new(),
            queue: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// The edges of the declarations in the queue, and of those that they hold.
    fn edges(mut self) -> Vec<Edge> {
        while let Some(item) = self.queue.pop() {
            self.declaration(&item);
        }
        self.edges
    }

    /// The edges of a declaration's fields and payloads, in terms of its parameters.
    fn declaration(&mut self, item: &Item) {
        let (types, params) = written(self.decls, self.shut, item);
        let owner = (item.clone(), params.as_slice());
        for t in &types {
            self.holds(t, Some(&owner));
        }
    }

    /// The edges that `ty` gives when it is held by `owner`, a declaration with its parameters.
    fn holds(&mut self, ty: &Ty, owner: Option<&(Item, &[GenericId])>) {
        match ty {
            Ty::Tuple(ts) => {
                for t in ts {
                    self.holds(t, owner);
                }
            }
            Ty::Con(item, args) => {
                let declared = is_declared(self.decls, item);
                if declared {
                    if let Some((from, params)) = owner {
                        for (j, a) in args.iter().enumerate() {
                            for (i, p) in params.iter().enumerate() {
                                if occurs(a, p) {
                                    let grows = *a != Ty::Param(p.clone());
                                    self.edges
                                        .push(((from.clone(), i), (item.clone(), j), grows));
                                }
                            }
                        }
                    }
                    if self.seen.insert(item.clone()) {
                        self.queue.push(item.clone());
                    }
                }
                for (j, t) in args.iter().enumerate() {
                    if !declared || self.kept.contains(&(item.clone(), j)) {
                        self.holds(t, owner);
                    }
                }
            }
            Ty::Spread(s) => self.holds(&s.elem, owner),
            _ => {}
        }
    }
}

fn is_declared(decls: &dyn Lookup, item: &Item) -> bool {
    decls
        .type_info(item)
        .is_some_and(|i| !matches!(i.def, TypeDefInfo::Builtin))
}

/// The types that a declaration writes for its fields and payloads, none if it is `shut`, and its
/// parameters.
fn written(
    decls: &dyn Lookup,
    shut: &dyn Fn(&Ty) -> bool,
    item: &Item,
) -> (Vec<Ty>, Vec<GenericId>) {
    let Some(info) = decls.type_info(item) else {
        return (Vec::new(), Vec::new());
    };
    let own = info.params.iter().map(|p| Ty::Param(p.clone())).collect();
    if shut(&Ty::Con(item.clone(), own)) {
        return (Vec::new(), info.params.clone());
    }
    let types: Vec<_> = match &info.def {
        TypeDefInfo::Record(fields) => fields.iter().map(|(_, t)| t).collect(),
        TypeDefInfo::Variants(vs) => vs.iter().flat_map(|(_, p)| p.iter()).collect(),
        TypeDefInfo::Builtin => Vec::new(),
    };
    let types = types.into_iter().map(|t| Ty::from_hir(t, None)).collect();
    (types, info.params.clone())
}

/// The parameters that declarations hold, among the declarations that `roots` name and those that
/// these name in turn: a declaration holds its parameter when one of its fields or payloads does,
/// as it is written.
fn kept(decls: &dyn Lookup, shut: &dyn Fn(&Ty) -> bool, roots: &[Ty]) -> HashSet<Node> {
    let mut names = Vec::new();
    for t in roots {
        named(t, &mut names);
    }
    let mut seen = HashSet::new();
    let mut declarations = Vec::new();
    while let Some(item) = names.pop() {
        if seen.insert(item.clone()) {
            let (types, params) = written(decls, shut, &item);
            for t in &types {
                named(t, &mut names);
            }
            declarations.push((item, types, params));
        }
    }
    let mut kept = HashSet::new();
    loop {
        let before = kept.len();
        for (item, types, params) in &declarations {
            for t in types {
                keep(decls, t, (item, params.as_slice()), &mut kept);
            }
        }
        if kept.len() == before {
            return kept;
        }
    }
}

/// The type constructors that a type is written with.
fn named(ty: &Ty, names: &mut Vec<Item>) {
    match ty {
        Ty::Con(item, args) => {
            names.push(item.clone());
            for t in args {
                named(t, names);
            }
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| named(t, names)),
        Ty::Spread(s) => named(&s.elem, names),
        _ => {}
    }
}

/// Adds the parameters of `owner` that `ty`, a type it writes, holds, given those that the
/// declarations in `kept` hold.
fn keep(decls: &dyn Lookup, ty: &Ty, owner: (&Item, &[GenericId]), kept: &mut HashSet<Node>) {
    match ty {
        Ty::Param(g) => {
            if let Some(i) = owner.1.iter().position(|p| p == g) {
                kept.insert((owner.0.clone(), i));
            }
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| keep(decls, t, owner, kept)),
        Ty::Spread(s) => keep(decls, &s.elem, owner, kept),
        Ty::Con(item, args) => {
            let declared = is_declared(decls, item);
            for (j, t) in args.iter().enumerate() {
                if !declared || kept.contains(&(item.clone(), j)) {
                    keep(decls, t, owner, kept);
                }
            }
        }
        _ => {}
    }
}

fn occurs(ty: &Ty, p: &GenericId) -> bool {
    match ty {
        Ty::Param(q) => q == p,
        Ty::Con(_, ts) | Ty::Tuple(ts) => ts.iter().any(|t| occurs(t, p)),
        Ty::Fn(f) => f.params.iter().any(|(_, t)| occurs(t, p)) || occurs(&f.ret, p),
        Ty::Spread(s) => occurs(&s.pack, p) || occurs(&s.elem, p),
        Ty::Handler(_) | Ty::SelfTy | Ty::App(..) | Ty::Var(_) | Ty::Value(_) | Ty::Error => false,
    }
}

/// The nodes to which each node has an edge.
fn successors(edges: &[Edge]) -> HashMap<&Node, Vec<&Node>> {
    let mut next: HashMap<&Node, Vec<&Node>> = HashMap::new();
    for (from, to, _) in edges {
        next.entry(from).or_default().push(to);
    }
    next
}

/// The nodes that paths from `start` reach, itself included.
fn reached<'n>(next: &HashMap<&'n Node, Vec<&'n Node>>, start: &'n Node) -> HashSet<&'n Node> {
    let mut seen = HashSet::new();
    let mut stack = vec![start];
    while let Some(n) = stack.pop() {
        if seen.insert(n) {
            stack.extend(next.get(n).into_iter().flatten());
        }
    }
    seen
}
