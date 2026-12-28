//! What a closure's code relies on of the closures that it is called with
//! ([`Function::object`](crate::mir::Function)): what a closure's object holds, and how it is
//! called. A closure made before an edit, which a running program still holds, has the object of
//! the code that made it. The edited code reads that object rightly only when both versions rely
//! on the same, and then takes the place of the first (run.closures-across-edits). Otherwise the
//! closure keeps the code that it was made with.
//!
//! The text names each type parameter by its place in the list that declares it, without the
//! place of its declaration, which an edit above it moves. A closure is in one declaration, whose
//! generics are its own or its block's, so nothing is lost.

use std::fmt::Write as _;

use stilt_hir::hir::{GenericId, Item, LocalId, Mode, Owner};
use stilt_types::ty::{FnTy, Row, RowParam, Tail, Ty};

use super::Lower;

impl Lower<'_> {
    /// What the code of a closure of the type `fty` relies on, which captures variables of the
    /// types `captured`, in the order that its object holds them, after what stands for the
    /// type parameters in scope. An operation of a handler, whose arguments come in one box, is
    /// `packed`.
    pub(crate) fn object_of(
        &self,
        captured: &[(LocalId, Ty)],
        fty: &FnTy,
        packed: bool,
    ) -> Box<str> {
        let mut out = Text(String::new());
        for (t, g) in &self.generics {
            out.ty(t);
            for (of, _) in &g.dicts {
                out.word(":");
                out.item(of);
            }
            out.word(if g.desc.is_some() { "!;" } else { ";" });
        }
        for (t, of, args) in &self.bound_args {
            out.ty(t);
            out.word(":");
            out.named(of, args);
            out.word(";");
        }
        out.word("[");
        out.list(captured.iter().map(|(_, t)| t));
        out.word(if packed { "]packed " } else { "]" });
        out.function(fty);
        out.0.into_boxed_str()
    }
}

/// A text of types, each named with its module.
struct Text(String);

impl Text {
    fn word(&mut self, s: &str) {
        self.0.push_str(s);
    }

    fn item(&mut self, i: &Item) {
        let _ = write!(self.0, "{}.{}", i.home, i.name);
    }

    fn generic(&mut self, g: &GenericId) {
        self.owned(&g.owner, g.index);
    }

    /// The type parameter, or the implicit row variable, at `index` of what `owner` declares.
    fn owned(&mut self, owner: &Owner, index: u32) {
        let of = if owner.member.is_some() { '\'' } else { '^' };
        let _ = write!(self.0, "{of}{index}");
    }

    fn list<'t>(&mut self, all: impl IntoIterator<Item = &'t Ty>) {
        for t in all {
            self.ty(t);
            self.word(",");
        }
    }

    fn named(&mut self, i: &Item, args: &[Ty]) {
        self.item(i);
        if !args.is_empty() {
            self.word("<");
            self.list(args);
            self.word(">");
        }
    }

    fn ty(&mut self, t: &Ty) {
        match t {
            Ty::Con(i, args) => self.named(i, args),
            Ty::Param(g) => self.generic(g),
            Ty::SelfTy => self.word("Self"),
            Ty::App(head, args) => {
                self.ty(head);
                self.word("<");
                self.list(args);
                self.word(">");
            }
            Ty::Tuple(ts) => {
                self.word("(");
                self.list(ts);
                self.word(")");
            }
            Ty::Fn(f) => self.function(f),
            Ty::Spread(s) => {
                self.word("...");
                self.ty(&s.pack);
                self.generic(&s.of);
                self.ty(&s.elem);
            }
            Ty::Handler(h) => {
                self.word("handler ");
                self.named(&h.effect, &h.args);
                self.word("(");
                self.list(&h.answer);
                self.word(")");
                self.row(&h.row);
            }
            Ty::Value(v) => {
                let _ = write!(self.0, "{v}");
            }
            // What inference left open is the type of no value, and code with the error type
            // never runs.
            Ty::Var(_) | Ty::Error => self.word("?"),
        }
    }

    fn function(&mut self, f: &FnTy) {
        self.word("fn");
        for (g, traits) in &f.generics {
            self.generic(g);
            for t in traits {
                self.word(":");
                self.item(t);
            }
            self.word(";");
        }
        for (g, of, args) in &f.bound_args {
            self.generic(g);
            self.word(":");
            self.named(of, args);
            self.word(";");
        }
        self.word("(");
        for (mode, t) in &f.params {
            self.word(match mode {
                Mode::Let => "",
                Mode::Inout => "inout ",
            });
            self.ty(t);
            self.word(",");
        }
        self.word(")");
        self.ty(&f.ret);
        self.row(&f.row);
    }

    fn row(&mut self, r: &Row) {
        self.word("/");
        if r.io {
            self.word("io,");
        }
        if let Some(t) = &r.raise {
            self.word("raise ");
            self.ty(t);
            self.word(",");
        }
        for (e, args) in &r.effects {
            self.named(e, args);
            self.word(",");
        }
        match &r.tail {
            Tail::Closed => {}
            Tail::Params(ps) => ps.iter().for_each(|p| match p {
                RowParam::Written(g) => self.generic(g),
                RowParam::Passed { owner, index } => {
                    self.word("of ");
                    self.owned(owner, *index);
                }
            }),
            Tail::Var(_) => self.word("?"),
        }
        self.word("/");
    }
}
