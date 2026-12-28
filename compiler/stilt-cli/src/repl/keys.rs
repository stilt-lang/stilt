//! The types that the keys of a binding's maps, sets and heaps name (repl.bindings-across-edits).
//!
//! A map and a set find a key by what `Hash` and `Eq` answered for it when it was inserted, and a
//! heap keeps the order that `Ord` gave its elements. So the value of a binding relies on what the
//! impls of the types in its keys answer, even when it holds no code. A list of the same keys
//! relies on none of it.

use std::collections::HashSet;

use stilt_hir::decls::TypeDefInfo;
use stilt_hir::hir::{GenericId, Item};
use stilt_mir::Interface;
use stilt_types::ty::Ty;

/// The types that hold keys, each by its module and its name: their first type argument is a key.
const KEYED: [(&str, &str); 3] = [
    ("std.prelude", "Map"),
    ("std.prelude", "Set"),
    ("std.collections", "Heap"),
];

/// The types that the keys of `ty` name: of each map, set and heap that it names, itself or through
/// the fields and payloads of the types it names, the types that the key names in the same way.
pub(super) fn of(interface: &Interface, ty: &Ty) -> Vec<Item> {
    let mut keys = Keys {
        interface,
        seen: HashSet::new(),
        found: Vec::new(),
    };
    keys.ty(ty, false);
    keys.found
}

/// The types found so far in keys, with each type constructor whose fields and payloads were read,
/// once in a key and once outside of any.
struct Keys<'a> {
    interface: &'a Interface,
    seen: HashSet<(Item, bool)>,
    found: Vec<Item>,
}

impl Keys<'_> {
    /// Reads a type, which stands in a key or doesn't.
    fn ty(&mut self, ty: &Ty, in_key: bool) {
        match ty {
            Ty::Con(item, args) => {
                self.item(item, in_key);
                for (i, arg) in args.iter().enumerate() {
                    let key = in_key || self.keyed(item, i, &mut HashSet::new());
                    self.ty(arg, key);
                }
            }
            Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().for_each(|t| self.ty(t, in_key)),
            Ty::Spread(s) => self.ty(&s.elem, in_key),
            // A type parameter stands for an argument, which is read where it is given.
            Ty::Param(_)
            | Ty::SelfTy
            | Ty::Fn(_)
            | Ty::Handler(_)
            | Ty::Var(_)
            | Ty::Value(_)
            | Ty::Error => {}
        }
    }

    fn item(&mut self, item: &Item, in_key: bool) {
        if !self.seen.insert((item.clone(), in_key)) {
            return;
        }
        if in_key {
            self.found.push(item.clone());
        }
        for t in held(self.interface, item) {
            self.ty(&t, in_key);
        }
    }

    /// Whether argument `i` of the type constructor `item` stands in a key: the first of a map's, a
    /// set's and a heap's, and that of a type which gives it to a key through its fields and
    /// payloads. `seen` are the arguments looked at on the way, since types may be recursive.
    fn keyed(&self, item: &Item, i: usize, seen: &mut HashSet<(Item, usize)>) -> bool {
        let native = |(home, name): &(&str, &str)| *item.home == **home && *item.name == **name;
        if KEYED.iter().any(native) {
            return i == 0;
        }
        let param = (self.interface.type_info(item)).and_then(|info| info.params.get(i));
        let Some(param) = param.filter(|_| seen.insert((item.clone(), i))) else {
            return false;
        };
        let held = held(self.interface, item);
        held.iter().any(|t| self.gives(t, param, seen))
    }

    /// Whether `ty`, a type of a field or a payload, gives the type parameter `param` to a key.
    fn gives(&self, ty: &Ty, param: &GenericId, seen: &mut HashSet<(Item, usize)>) -> bool {
        match ty {
            Ty::Con(item, args) => (0..).zip(args).any(|(i, arg)| {
                self.gives(arg, param, seen) || names(arg, param) && self.keyed(item, i, seen)
            }),
            Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().any(|t| self.gives(t, param, seen)),
            Ty::Spread(s) => self.gives(&s.elem, param, seen),
            _ => false,
        }
    }
}

/// The types of the fields and payloads of a type constructor.
fn held(interface: &Interface, item: &Item) -> Vec<Ty> {
    let of = |t| Ty::from_hir(t, None);
    match interface.type_info(item).map(|info| &info.def) {
        Some(TypeDefInfo::Record(fields)) => fields.iter().map(|(_, t)| of(t)).collect(),
        Some(TypeDefInfo::Variants(variants)) => {
            variants.iter().flat_map(|(_, p)| p).map(of).collect()
        }
        Some(TypeDefInfo::Builtin) | None => Vec::new(),
    }
}

/// Whether a type names the type parameter `param`.
fn names(ty: &Ty, param: &GenericId) -> bool {
    match ty {
        Ty::Param(p) => p == param,
        Ty::Con(_, ts) | Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().any(|t| names(t, param)),
        Ty::Spread(s) => names(&s.elem, param),
        _ => false,
    }
}

#[cfg(test)]
mod tests;
