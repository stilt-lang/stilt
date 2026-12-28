//! Closures, and key paths, which stand for closures (expressions.key-paths).

use stilt_diag::codes;
use stilt_hir::hir::{self, ClosureParam, ExprKind, LocalId, Mode};
use stilt_syntax::TextRange;

use super::members::Unqualified;
use super::{Cx, State, error_node, node};
use crate::tast;
use crate::ty::{FnLimits, Row, Ty};

/// Whether an expression is a key path: `.` followed by fields, indexes and calls.
pub(super) fn key_path(e: &hir::Expr) -> bool {
    match &e.kind {
        ExprKind::KeyRoot => true,
        ExprKind::Field(base, _) | ExprKind::Index(base, _) => key_path(base),
        ExprKind::Call(callee, _) => key_path(callee),
        _ => false,
    }
}

/// The key path `e` with its root replaced by the variable `v`. The arguments and indexes in
/// the chain are expressions of their own, where a key path starts afresh.
fn rebase(e: &hir::Expr, v: LocalId) -> hir::Expr {
    let kind = match &e.kind {
        ExprKind::KeyRoot => ExprKind::Local(v),
        ExprKind::Field(base, field) => ExprKind::Field(Box::new(rebase(base, v)), field.clone()),
        ExprKind::Index(base, index) => ExprKind::Index(Box::new(rebase(base, v)), index.clone()),
        ExprKind::Call(callee, args) => ExprKind::Call(Box::new(rebase(callee, v)), args.clone()),
        _ => return e.clone(),
    };
    hir::Expr { kind, at: e.at }
}

/// The variable that a chain of fields, indexes and calls starts at, if it starts at one.
fn root(e: &hir::Expr) -> Option<LocalId> {
    let mut e = e;
    loop {
        e = match &e.kind {
            ExprKind::Field(base, _) | ExprKind::Index(base, _) => base,
            ExprKind::Call(callee, _) => callee,
            ExprKind::Local(v) => return Some(*v),
            _ => return None,
        };
    }
}

/// A function type's parameters, return type, row and limits.
type Parts = (Vec<(Mode, Ty)>, Ty, Row, FnLimits);

impl State<'_> {
    /// Where the key path stands whose chain holds the call `call`, if one does, and whether the
    /// call's receiver is all that the key path starts at.
    pub(super) fn key_path_of(&self, call: &Unqualified<'_>) -> Option<(TextRange, bool)> {
        let Unqualified::Method { receiver, .. } = call else {
            return None;
        };
        let start = root(receiver).filter(|_| !self.key_paths.is_empty())?;
        let (_, at) = self.key_paths.iter().find(|(v, _)| *v == start)?;
        Some((*at, matches!(receiver.kind, ExprKind::Local(_))))
    }

    /// expressions.key-paths: `.chain` means `|x| x.chain` where a function type of one parameter
    /// is expected.
    pub(super) fn key_path_closure(&mut self, expected: Option<&Ty>, e: &hir::Expr) -> tast::Expr {
        let expected = expected.map(|t| self.resolved(t));
        match expected {
            Some(Ty::Fn(f)) if matches!(f.params.as_slice(), [(Mode::Let, _)]) => {
                let param = f.params[0].1.clone();
                let v = self.synthetic("it");
                self.locals.insert(v, param.clone());
                self.key_paths.push((v, e.at));
                let mut inner = Cx::new(f.ret.clone());
                self.enter_regions(&mut inner);
                let body = self.check(&mut inner, &f.ret, &rebase(e, v));
                self.settle(&inner.effects, &f.row, false);
                let p = tast::Pat {
                    kind: tast::PatKind::Bind(v),
                    ty: param.clone(),
                    at: e.at,
                };
                let ty = Ty::limited_func(vec![(Mode::Let, param)], f.ret, f.row, f.limits);
                node(tast::ExprKind::Closure(vec![p], Box::new(body)), ty, e.at)
            }
            Some(Ty::Error) => error_node(e.at),
            _ => {
                let message = "a key path is allowed only where a function type is expected";
                self.error(codes::E0324, e.at, message.to_owned());
                error_node(e.at)
            }
        }
    }

    /// A closure's parameter, whose type is `expected` where the closure's type is expected.
    fn closure_param(&mut self, cx: &mut Cx, p: &ClosureParam, expected: Option<&Ty>) -> tast::Pat {
        let ty = match (&p.annotation, expected) {
            (Some(a), Some(t)) => {
                // A parameter whose annotation contradicts its expected type has the error
                // type.
                let a = self.of_hir(a);
                if self.agrees(p.pattern.at, t, &a) {
                    a
                } else {
                    Ty::Error
                }
            }
            (Some(a), None) => self.of_hir(a),
            (None, Some(t)) => t.clone(),
            (None, None) => self.fresh(p.pattern.at),
        };
        let checked = self.pattern(cx, &p.pattern, &ty);
        self.require_irrefutable(&p.pattern);
        checked
    }

    /// The type a closure of `n` parameters is expected to have: a spread among the expected
    /// parameters takes as many as the closure has (variadics.pack-inference).
    fn fitted(&mut self, t: &Ty, n: usize) -> Ty {
        match self.resolved(t) {
            Ty::Fn(mut f) if f.has_spread() => {
                f.params = self.table.fit_params(&f.params, n);
                Ty::Fn(f)
            }
            t => t,
        }
    }

    /// The context of a closure literal's body: it knows its row's effects
    /// (handlers.performing-operation), and a `resume` in it is its operation's, which E0514 rules
    /// out (handlers.resume-outside-operation).
    fn closure_cx(&self, cx: &Cx, ret: &Ty, row: &crate::ty::Row) -> Cx {
        let mut inner = Cx::new(ret.clone());
        self.enter_regions(&mut inner);
        inner.known = self.table.row_contents(row).effects;
        inner.resume.clone_from(&cx.resume);
        inner
    }

    /// The return type, row and limits of a closure checked against no function type: each to be
    /// inferred, its limits those of the type it is unified with later, or none
    /// (declarations.function-type-limits).
    fn unexpected(&mut self, at: TextRange) -> (Ty, Row, FnLimits) {
        let ret = self.fresh(at);
        (ret, self.table.fresh_row(true), self.table.fresh_limits())
    }

    pub(super) fn closure(
        &mut self,
        cx: &mut Cx,
        expected: Option<&Ty>,
        at: TextRange,
        params: &[ClosureParam],
        body: &hir::Expr,
    ) -> tast::Expr {
        // A closure expected to have the error type, or the wrong number of parameters, has
        // the error type, and so do its parameters.
        let unknown = || {
            (
                params
                    .iter()
                    .map(|_| (Mode::Let, Ty::Error))
                    .collect::<Vec<_>>(),
                Ty::Error,
            )
        };
        let unknown_row = self.table.fresh_row(false);
        let expected = expected.map(|t| self.fitted(t, params.len()));
        let expected = expected.as_ref();
        let (arity_ok, expected_fn): (bool, Option<Parts>) =
            match expected.map(|t| self.resolved(t)) {
                Some(Ty::Fn(f)) if f.params.len() == params.len() => {
                    (true, Some((f.params, f.ret, f.row, f.limits)))
                }
                Some(Ty::Fn(f)) => {
                    let (n, m) = (params.len(), f.params.len());
                    let message = format!(
                        "this closure takes {n} parameter{}, but {m} {} expected",
                        if n == 1 { "" } else { "s" },
                        if m == 1 { "is" } else { "are" }
                    );
                    self.error(codes::E0315, at, message);
                    let (ps, ret) = unknown();
                    (false, Some((ps, ret, unknown_row, FnLimits::default())))
                }
                Some(Ty::Error) => {
                    let (ps, ret) = unknown();
                    (true, Some((ps, ret, unknown_row, FnLimits::default())))
                }
                _ => (true, None),
            };
        let patterns: Vec<tast::Pat> = params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let expected = expected_fn.as_ref().map(|(ps, ..)| ps[i].1.clone());
                self.closure_param(cx, p, expected.as_ref())
            })
            .collect();
        let (ret, row, limits) = match expected_fn {
            Some((_, ret, row, limits)) => (ret, row, limits),
            None => self.unexpected(body.at),
        };
        let mut inner = self.closure_cx(cx, &ret, &row);
        let b = self.check(&mut inner, &ret, body);
        self.settle(&inner.effects, &row, false);
        let ty = if arity_ok {
            // An `inout` parameter makes an `inout` parameter of the closure's type
            // (expressions.inout-closure-parameters).
            let params = params
                .iter()
                .zip(&patterns)
                .map(|(param, p)| (param.mode, p.ty.clone()))
                .collect();
            Ty::limited_func(params, ret, row, limits)
        } else {
            Ty::Error
        };
        node(tast::ExprKind::Closure(patterns, Box::new(b)), ty, at)
    }
}
