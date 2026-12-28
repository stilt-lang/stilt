//! The types of a session's bindings, and whether an edit changed them
//! (repl.bindings-across-edits).
//!
//! A binding keeps the declarations of the types its type names, and of the types that their
//! fields and payloads name in turn, as they were when it was bound: its value has the layout
//! that those declarations gave, so it keeps its meaning while they stay as they were. A value
//! that holds code relies on more than its type names: the code reads values of any type, and
//! calls functions of the program with the arguments that they took when it was compiled. So a
//! binding whose type holds code is dropped when anything changes that the program declares
//! ([`stilt_mir::Interface`]). An edit of bodies alone drops a binding only when it changes what
//! `Hash`, `Eq` or `Ord` answers ([`stilt_mir::Answers`]): one that holds code, and one whose maps,
//! sets or heaps have keys of a type that the impl is for ([`keys`]).

use stilt_db::{Database, Program};
use stilt_hir::decls::{TypeDefInfo, TypeInfo};
use stilt_hir::hir::{self, Item, Name};
use stilt_mir::Interface;
use stilt_types::ty::Ty;

use super::keys;

/// The native types whose values hold code that their declarations don't show, each by its module
/// and its name: the function that computes a lazy value and those of an iterator's adapters. A
/// task holds none by the time a binding holds the task, since it ends before the input that
/// started it does (tasks.with-waits).
const HOLD_CODE: [(&str, &str); 2] = [("std.lazy", "Lazy"), ("std.view", "Iter")];

/// A binding of the session, as the database's side keeps it.
#[derive(Clone, Debug)]
pub(super) struct Binding {
    pub(super) id: u32,
    pub(super) name: Name,
    pub(super) ty: Ty,
    /// Its type as a program writes it, for notes.
    pub(super) shown: String,
    /// The declarations of the types its type names, in turn, as they were when it was bound.
    decls: Vec<(Item, Option<TypeInfo>)>,
    /// Whether its type holds code: a function type, a handler's or one of [`HOLD_CODE`].
    holds_code: bool,
    /// The types that the keys of its maps, its sets and its heaps name.
    keys: Vec<Item>,
}

impl Binding {
    pub(super) fn new(db: &Database, program: Program, id: u32, name: Name, ty: Ty) -> Self {
        let interface = stilt_mir::interface_of(db, program);
        let mut named = Named {
            interface: &interface,
            decls: Vec::new(),
            holds_code: false,
        };
        named.ty(&ty);
        let (decls, holds_code) = (named.decls, named.holds_code);
        Self {
            id,
            name,
            shown: stilt_types::input::shown(db, program, &ty),
            keys: keys::of(&interface, &ty),
            ty,
            decls,
            holds_code,
        }
    }

    /// Whether its value relies on what an impl of `Hash`, `Eq` or `Ord` answers.
    pub(super) fn relies_on_answers(&self) -> bool {
        self.holds_code || !self.keys.is_empty()
    }

    /// The note that drops the binding, if an edit changed its type, in the program that
    /// declares `now`, where `changes` tells what changed since the binding's last look, and
    /// `answered` which impls of `Hash`, `Eq` and `Ord` answer otherwise since.
    pub(super) fn dropped(
        &self,
        now: &Interface,
        changes: &[String],
        answered: &[(Item, Item)],
    ) -> Option<String> {
        let (name, shown) = (self.name, &self.shown);
        let differs =
            |(item, info): &(Item, Option<TypeInfo>)| now.type_info(item) != info.as_ref();
        if self.decls.iter().any(differs) {
            return Some(format!(
                "note: `{name}` is dropped, since the edit changed its type, `{shown}`\n"
            ));
        }
        if let Some((of, owner)) = answered.iter().find(|(_, o)| self.keys.contains(o)) {
            let (of, owner) = (of.name, owner.name);
            return Some(format!(
                "note: `{name}` is dropped, since its type, `{shown}`, relies on what `{of}` \
                 answers for `{owner}`, which the edit changed\n"
            ));
        }
        let first = changes.first().filter(|_| self.holds_code)?;
        let among = match changes.len() {
            1 => String::new(),
            n => format!(", among {n} changes"),
        };
        Some(format!(
            "note: `{name}` is dropped, since its type, `{shown}`, holds code, and the edit \
             {first}{among}\n"
        ))
    }
}

/// The declarations that a type names, in turn.
struct Named<'a> {
    interface: &'a Interface,
    decls: Vec<(Item, Option<TypeInfo>)>,
    holds_code: bool,
}

impl Named<'_> {
    fn ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Con(item, args) => {
                self.item(item);
                for t in args {
                    self.ty(t);
                }
            }
            Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().for_each(|t| self.ty(t)),
            Ty::Spread(s) => self.ty(&s.elem),
            Ty::Fn(_) | Ty::Handler(_) => self.holds_code = true,
            Ty::Param(_) | Ty::SelfTy | Ty::Var(_) | Ty::Value(_) | Ty::Error => {}
        }
    }

    fn hir(&mut self, ty: &hir::Ty) {
        match ty {
            hir::Ty::Con(item, args) => {
                self.item(item);
                for t in args {
                    self.hir(t);
                }
            }
            hir::Ty::Tuple(ts) | hir::Ty::App(_, ts) => ts.iter().for_each(|t| self.hir(t)),
            hir::Ty::Fn(_) | hir::Ty::Handler(_) => self.holds_code = true,
            hir::Ty::Spread(_, t) => self.hir(t),
            hir::Ty::Param(_) | hir::Ty::SelfTy | hir::Ty::Value(_) | hir::Ty::Error => {}
        }
    }

    fn item(&mut self, item: &Item) {
        if self.decls.iter().any(|(i, _)| i == item) {
            return;
        }
        let native = |(home, name): &(&str, &str)| *item.home == **home && *item.name == **name;
        self.holds_code |= HOLD_CODE.iter().any(native);
        let info = self.interface.type_info(item).cloned();
        self.decls.push((item.clone(), info.clone()));
        match info.map(|i| i.def) {
            Some(TypeDefInfo::Record(fields)) => fields.iter().for_each(|(_, t)| self.hir(t)),
            Some(TypeDefInfo::Variants(variants)) => {
                variants
                    .iter()
                    .flat_map(|(_, p)| p)
                    .for_each(|t| self.hir(t));
            }
            Some(TypeDefInfo::Builtin) | None => {}
        }
    }
}
