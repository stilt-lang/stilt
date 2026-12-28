//! The sites of facts.in-place-promise: writes in place under `without alloc`
//! (facts.writes-in-place), the copy at a call of an in-place parameter (facts.copy-at-call), and
//! the operations that may not end (facts.div).

use stilt_hir::hir::{Limits, LocalId, Mode};
use stilt_syntax::{TextRange, TextSize};

use super::super::in_place::{called, handed, is_window, written_list};
use super::super::limits::describe;
use super::super::{Fact, Pending, Site, StoredCall};
use super::{Finder, through_index};
use crate::tast::{Arg, Callee, Expr, ExprKind, Stmt};
use crate::ty::Ty;

impl Finder<'_> {
    /// The name of a binding, as messages write it.
    fn named(&self, v: LocalId) -> String {
        self.scope
            .body
            .locals
            .get(v.0 as usize)
            .map_or_else(|| "_".to_owned(), |n| format!("`{n}`"))
    }

    /// facts.writes-in-place: whether an assignment to `p`, the statement `s`, writes in place:
    /// under `without alloc`, an element of a list `b` that holds its own storage, `b[i]` or, when
    /// its elements aren't of a copy-on-write type, a part of one. Its site waits for the modes to
    /// say whether modes.shared-writes makes the write shared.
    pub(super) fn in_place(&self, s: &Stmt, p: &Expr) -> bool {
        if !self.scope.limits.alloc {
            return false;
        }
        let Some(v) = written_list(self.decls, p) else {
            return false;
        };
        if self.storage.own(v, s.at.start()).is_none() {
            return false;
        }
        self.push(Site {
            pending: Some(Pending {
                binding: v,
                modified: s.at,
                callee: None,
            }),
            ..Site::new(p.at, Vec::new())
        });
        true
    }

    /// facts.writes-in-place: whether a call is `view.into` or `view.split` on a list that the body
    /// holds the own storage of, under `without alloc`, which then copies nothing unless it is
    /// shared.
    pub(super) fn window(&self, c: &Callee, args: &[Arg]) -> bool {
        if !self.scope.limits.alloc || !is_window(c) {
            return false;
        }
        let Some(a) = args.first().filter(|a| a.mode == Mode::Inout) else {
            return false;
        };
        // A list of the error type allocates nothing that is reported (errors.error-type).
        if a.value.ty == Ty::Error {
            return true;
        }
        let Some(v) = super::super::in_place::named_list(a) else {
            return false;
        };
        if self.storage.own(v, a.value.at.start()).is_none() {
            return false;
        }
        self.push(Site {
            pending: Some(Pending {
                binding: v,
                modified: a.value.at,
                callee: None,
            }),
            ..Site::new(a.value.at, Vec::new())
        });
        true
    }

    /// facts.copy-at-call: each argument of a call that goes to an in-place parameter and needs a
    /// copy, which allocates and copies at the argument; and each `inout` argument that needs none
    /// unless modes.shared-writes makes its modification shared.
    pub(super) fn copies(&self, c: &Callee, args: &[Arg]) {
        let Some(callee) = called(self.decls, c) else {
            return;
        };
        let Some(params) = self.scope.in_place.get(&callee) else {
            return;
        };
        for (_, a) in args.iter().enumerate().filter(|(i, _)| params.contains(i)) {
            // An `inout` argument through an index already allocates, a list literal is a
            // value that nothing else holds, and an argument of the error type causes nothing
            // that is reported (errors.error-type).
            if (a.mode == Mode::Inout && through_index(&a.value))
                || matches!(a.value.kind, ExprKind::List(_))
                || a.value.ty == Ty::Error
            {
                continue;
            }
            match (handed(&self.storage, a), a.value.kind.clone()) {
                (Some(_), ExprKind::Local(v)) if a.mode == Mode::Inout => self.push(Site {
                    pending: Some(Pending {
                        binding: v,
                        modified: a.value.at,
                        callee: Some(callee.clone()),
                    }),
                    ..Site::new(a.value.at, Vec::new())
                }),
                (Some(_), _) => {}
                (None, kind) => {
                    let (what, because) = match kind {
                        ExprKind::Local(v) => {
                            let named = self.named(v);
                            let later = self.storage.later_use(v, a.value.at.start());
                            let because =
                                later.map(|at| (at, format!("{named} is used again here")));
                            (named, because)
                        }
                        _ => ("this argument".to_owned(), None),
                    };
                    let fact = copied(&what, &describe(self.scope.module, &callee));
                    self.push(Site {
                        alloc: Some(fact.clone()),
                        copy: Some(fact),
                        because,
                        ..Site::new(a.value.at, Vec::new())
                    });
                }
            }
        }
    }

    /// What a call through the function value `f` goes through: as messages name it, whether
    /// that is a non-escaping parameter of the body's function, and the local binding it is, if
    /// it is one; or `None` for a closure literal called where it is written, whose body's sites
    /// are the caller's (facts.div).
    fn through(&self, f: &Expr) -> Option<(String, bool, Option<LocalId>)> {
        let body = self.scope.body;
        Some(match &f.instantiated().kind {
            ExprKind::Field(_, name) => (format!("the field `{name}`"), false, None),
            ExprKind::Local(v) if body.params.iter().any(|(_, p)| p == v) => {
                if body.passing.contains(v) {
                    (format!("the parameter {}", self.named(*v)), true, Some(*v))
                } else {
                    let named = self.named(*v);
                    (format!("the `escaping` parameter {named}"), false, Some(*v))
                }
            }
            ExprKind::Local(v) => (format!("the local {}", self.named(*v)), false, Some(*v)),
            ExprKind::Closure(..) => return None,
            _ => ("a function value".to_owned(), false, None),
        })
    }

    /// facts.div and facts.stored-calls: a call through a function value that a field, a local
    /// binding or a parameter marked `escaping` holds, or any value but a parameter that isn't
    /// escaping and a closure literal written there, is a stored call, with the limits of the
    /// value's type, and may not end unless its type names `div`. A call through a parameter that
    /// isn't escaping is kept for the limited closures around it (facts.limited-function-values).
    pub(super) fn stored_call(&self, e: &Expr, f: &Expr) {
        let Some((through, param, local)) = self.through(f) else {
            return;
        };
        let limits = limits_of(&f.ty);
        let fact = Fact {
            this: format!("this call through {through}"),
            a: format!("a call through {through}"),
        };
        self.push(Site {
            div: (!param && !limits.div).then(|| fact.clone()),
            stored: Some(StoredCall {
                limits,
                fact,
                param,
                local,
            }),
            ..Site::new(e.at, Vec::new())
        });
    }

    /// facts.stored-calls: a stored function value given as the argument of a parameter that
    /// isn't escaping counts as a call through it, at the argument, since the callee calls it, and
    /// so does a non-escaping parameter of the body's function given that way, for the limited
    /// closures around it. A closure literal, a function named as a value and a constructor are
    /// no stored values.
    pub(super) fn passed(&self, args: &[Arg]) {
        for a in args.iter().filter(|a| a.passes) {
            let value = a.value.instantiated();
            if !matches!(value.ty, Ty::Fn(_))
                || matches!(
                    value.kind,
                    ExprKind::Callee(..) | ExprKind::Constructor(..) | ExprKind::Closure(..)
                )
            {
                continue;
            }
            let Some((through, param, local)) = self.through(value) else {
                continue;
            };
            let fact = Fact {
                this: format!("the callee's call through {through}"),
                a: format!("a call through {through}"),
            };
            self.push(Site {
                stored: Some(StoredCall {
                    limits: limits_of(&value.ty),
                    fact,
                    param,
                    local,
                }),
                ..Site::new(a.value.at, Vec::new())
            });
        }
    }

    /// handlers.implicit-effects-and-capabilities: a performance calls its handler's operation,
    /// which may not end, and allocates the rest of the performance, which a handler may keep to
    /// resume (facts.allocation).
    pub(super) fn performs(&self, e: &Expr, effect: &stilt_hir::hir::Item, op: &str) {
        let performed = format!("`{}.{op}`", effect.name);
        let fact = Fact {
            this: format!("this performance of {performed}"),
            a: format!("a performance of {performed}"),
        };
        // facts.stored-calls: through a value whose type names no limit.
        let stored = StoredCall {
            limits: Limits::default(),
            fact: fact.clone(),
            param: false,
            local: None,
        };
        self.push(Site {
            div: Some(fact.clone()),
            alloc: Some(fact),
            stored: Some(stored),
            ..Site::new(e.at, Vec::new())
        });
    }

    /// facts.div: a `while` loop may not end, at its `while`, and a `loop`, at its `loop`.
    pub(super) fn diverges(&self, e: &Expr) {
        let (keyword, len) = match e.kind {
            ExprKind::Loop(_) => ("`loop`", 4),
            _ => ("`while` loop", 5),
        };
        let at = TextRange::at(e.at.start(), TextSize::from(len));
        // facts.closest-rule: what the counting loop needs.
        let need =
            (self.scope.accepted.loop_need(e.at)).map(|n| (super::super::Effect::Div, n.clone()));
        self.push(Site {
            div: Some(Fact::noun(keyword)),
            need,
            ..Site::new(at, Vec::new())
        });
    }
}

/// The limits of a function value's type, none for any other type
/// (declarations.function-type-limits).
fn limits_of(t: &Ty) -> Limits {
    match t {
        Ty::Fn(f) => f.limits.known(),
        _ => Limits::default(),
    }
}

/// The fact of an argument copied for a callee that updates it in place (facts.copy-at-call).
fn copied(what: &str, callee: &str) -> Fact {
    let a = if what == "this argument" {
        "an argument"
    } else {
        what
    };
    Fact {
        this: format!("passing {what} to {callee} copies it, which"),
        a: format!("a copy of {a} for {callee}"),
    }
}
