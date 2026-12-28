//! What runs after a `resume`, in an operation's body of a handler that takes control. The body
//! resumes at most once on each path (handlers.resume-at-most-once): never in a loop, a spread or
//! a closure literal, never twice in sequence, never in a branch after another branch that
//! resumed, and never in an arm of a `catch` whose operand may raise after it resumed.

use stilt_diag::{Diagnostic, codes};
use stilt_hir::hir::BinaryOp;
use stilt_syntax::TextRange;

use super::marking::needs_try;
use crate::tast::walk::{self, Part};
use crate::tast::{Arm, Block, Expr, ExprKind, Stmt, StmtKind};
use crate::ty::Ty;

const MESSAGE: &str = "this may resume a second time, but a handler resumes at most once on each \
                       path, so that no continuation is copied";

/// Every `resume` in `e`, outside the handler literals in it, whose own operations [`errors`]
/// checks.
fn resumes(e: &Expr, found: &mut Vec<TextRange>) {
    match &e.kind {
        ExprKind::Resume(x) => {
            found.push(e.at);
            if let Some(x) = x {
                resumes(x, found);
            }
        }
        ExprKind::Handler(_) => {}
        _ => walk::children(e)
            .into_iter()
            .for_each(|x| resumes(x, found)),
    }
}

/// What following an operation's body in evaluation order finds.
#[derive(Default)]
struct Path {
    /// Each `resume` that may run a second time.
    again: Vec<TextRange>,
    /// Whether the operand of the innermost `catch` around, or the body, may raise after a
    /// `resume`.
    late: bool,
}

/// Whether `e` raises once its parts are evaluated: a `raise`, or a call whose row does.
fn raises(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Raise(x) => x.ty != Ty::Error,
        _ => needs_try(e),
    }
}

impl Path {
    /// Follows `e` in evaluation order and tells whether a path through it may have resumed by its
    /// end, given `resumed` before it. A `return`, `break`, `continue` or `raise` ends its path.
    fn follow(&mut self, resumed: bool, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Resume(x) => {
                let before = x.iter().fold(resumed, |r, x| self.follow(r, x));
                if before {
                    self.again.push(e.at);
                }
                true
            }
            ExprKind::Handler(_) => resumed,
            ExprKind::Closure(..) => {
                resumes(e, &mut self.again);
                resumed
            }
            // A `resume` in a loop or a spread may run twice, and what follows either runs after it.
            ExprKind::Loop(_) | ExprKind::While(..) | ExprKind::For(..) | ExprKind::Spread(_) => {
                let before = self.again.len();
                resumes(e, &mut self.again);
                let holds = self.again.len() > before;
                self.parts(resumed, e);
                resumed || holds
            }
            ExprKind::If(c, b, alt) | ExprKind::IfLet(_, c, b, alt) => {
                let r = self.follow(resumed, c);
                let taken = self.block(r, b);
                let other = alt.as_deref().map_or(r, |a| self.follow(r, a));
                taken || other
            }
            ExprKind::Match(s, arms) => {
                let r = self.follow(resumed, s);
                self.arms(r, arms) || r
            }
            ExprKind::Try(s, Some(c)) => {
                let around = std::mem::take(&mut self.late);
                let r = self.follow(resumed, s);
                let late = std::mem::replace(&mut self.late, around);
                self.arms(resumed || late, &c.arms) || r
            }
            ExprKind::Else(a, b) | ExprKind::Binary(BinaryOp::And | BinaryOp::Or, a, b) => {
                // The right operand is followed whether or not the left one resumed, so that its
                // `resume`s are reported.
                let r = self.follow(resumed, a);
                self.follow(r, b) || r
            }
            ExprKind::Return(_) | ExprKind::Break | ExprKind::Continue => {
                self.parts(resumed, e);
                false
            }
            _ => {
                let r = self.parts(resumed, e);
                self.late |= r && raises(e);
                r && !matches!(e.kind, ExprKind::Raise(_))
            }
        }
    }

    /// Follows what `e` holds, in sequence.
    fn parts(&mut self, resumed: bool, e: &Expr) -> bool {
        walk::parts(e).into_iter().fold(resumed, |r, p| match p {
            Part::Expr(x) => self.follow(r, x),
            Part::Block(b) => self.block(r, b),
        })
    }

    fn block(&mut self, resumed: bool, b: &Block) -> bool {
        b.iter().fold(resumed, |r, s| self.stmt(r, s))
    }

    fn stmt(&mut self, resumed: bool, s: &Stmt) -> bool {
        match &s.kind {
            // patterns.let-else: the `else` leaves the block, so what follows runs after the value
            // alone.
            StmtKind::Let(b) | StmtKind::Var(b) => {
                let r = self.follow(resumed, &b.value);
                if let Some(otherwise) = &b.otherwise {
                    self.follow(r, otherwise);
                }
                r
            }
            _ => (walk::stmt_exprs(s).into_iter()).fold(resumed, |r, x| self.follow(r, x)),
        }
    }

    /// The arms of a `match` or a `catch`, each a path of its own from `resumed`.
    fn arms(&mut self, resumed: bool, arms: &[Arm]) -> bool {
        arms.iter().fold(false, |any, a| {
            let guarded = a.guard.iter().fold(resumed, |r, g| self.follow(r, g));
            self.follow(guarded, &a.body) || any
        })
    }
}

/// E0514 at each `resume` of a body that may run a second time, in source order.
pub(super) fn errors(block: &Block) -> Vec<Diagnostic> {
    let mut path = Path::default();
    walk::exprs_of_block(block, &mut |e| {
        if let ExprKind::Handler(h) = &e.kind
            && h.control
        {
            for (_, op) in &h.ops {
                if let ExprKind::Closure(_, body) = &op.kind {
                    path.follow(false, body);
                }
            }
        }
    });
    let mut found = path.again;
    found.sort_by_key(|at| at.start());
    found.dedup_by_key(|at| at.start());
    found
        .into_iter()
        .map(|at| Diagnostic::new(codes::E0514, at, MESSAGE))
        .collect()
}
