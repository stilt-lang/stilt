//! The limits of function types (declarations.function-type-limits): those written, and those of
//! the type of a closure literal or of a function named as a value, which unification gives them.
//! Inference never gives a type limits of its own, so open ones that nothing solves are none.
//! This module also gives the frozen form of types, which holds them as known ones.

use stilt_hir::hir::Limits;

use super::{FnTy, Row, Table, Ty, apply};

/// What a function type limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FnLimits {
    /// The limits it names, a set.
    Known(Limits),
    /// The limits of a closure literal's type or of a function named as a value, by their place in
    /// the body's [`Table`]: those of the type it is unified with, or none.
    Open(u32),
}

impl Default for FnLimits {
    fn default() -> Self {
        Self::Known(Limits::default())
    }
}

impl FnLimits {
    /// The limits as frozen types hold them: open ones, of a frozen type, are none.
    #[must_use]
    pub fn known(self) -> Limits {
        match self {
            Self::Known(l) => l,
            Self::Open(_) => Limits::default(),
        }
    }
}

impl Table {
    /// Open limits, which the first known ones that unification meets solve.
    ///
    /// # Panics
    ///
    /// If a body has more than 4G of them.
    pub fn fresh_limits(&mut self) -> FnLimits {
        let id = u32::try_from(self.limits.len()).expect("under 4G limits");
        self.limits.push(None);
        FnLimits::Open(id)
    }

    /// The limits with every link followed: known ones, or open ones that nothing has solved.
    #[must_use]
    pub fn resolve_limits(&self, l: FnLimits) -> FnLimits {
        match l {
            FnLimits::Open(i) => match self.limits.get(i as usize).copied().flatten() {
                Some(solved) => self.resolve_limits(solved),
                None => l,
            },
            FnLimits::Known(_) => l,
        }
    }

    /// Makes two function types' limits one, and tells whether they can be: known ones must be
    /// the same set, and open ones become the others (declarations.function-type-limits).
    pub fn unify_limits(&mut self, a: FnLimits, b: FnLimits) -> bool {
        match (self.resolve_limits(a), self.resolve_limits(b)) {
            (FnLimits::Known(x), FnLimits::Known(y)) => x == y,
            (FnLimits::Open(i), FnLimits::Open(j)) if i == j => true,
            (FnLimits::Open(i), other) | (other, FnLimits::Open(i)) => {
                if let Some(slot) = self.limits.get_mut(i as usize) {
                    *slot = Some(other);
                }
                true
            }
        }
    }

    /// The limits that a function type has now, none while they are open.
    #[must_use]
    pub fn limits_of(&self, l: FnLimits) -> Limits {
        self.resolve_limits(l).known()
    }

    /// The type with every solved variable replaced, at every depth, and every row replaced by
    /// what it holds: the form of types after inference, which the later phases read.
    #[must_use]
    pub fn freeze(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Con(item, args) => {
                Ty::Con(item.clone(), args.iter().map(|a| self.freeze(a)).collect())
            }
            Ty::Tuple(ts) => {
                Ty::Tuple(self.expand(ts, &mut |t, p| t.freeze(p), &mut |t, x, _| t.freeze(x)))
            }
            Ty::Spread(s) => Ty::spread(self.freeze(&s.pack), s.of.clone(), self.freeze(&s.elem)),
            Ty::App(head, ts) => apply(
                self.freeze(head),
                ts.iter().map(|t| self.freeze(t)).collect(),
            ),
            Ty::Fn(f) => Ty::Fn(Box::new(FnTy {
                generics: f.generics.clone(),
                bound_args: f.bound_args_with(|a| self.freeze(a)),
                params: self.expand_params(&f.params, &mut |t, p| t.freeze(p), &mut |t, x, _| {
                    t.freeze(x)
                }),
                ret: self.freeze(&f.ret),
                row: self.freeze_row(&f.row),
                limits: FnLimits::Known(self.limits_of(f.limits)),
            })),
            Ty::Handler(h) => Ty::Handler(Box::new(super::HandlerTy {
                effect: h.effect.clone(),
                args: h.args.iter().map(|t| self.freeze(t)).collect(),
                answer: h.answer.as_ref().map(|t| self.freeze(t)),
                row: self.freeze_row(&h.row),
            })),
            t @ (Ty::Param(_) | Ty::SelfTy | Ty::Var(_) | Ty::Value(_) | Ty::Error) => t.clone(),
        }
    }

    /// The effects a row holds after inference, with its raise type frozen. Its tail is closed
    /// or holds row parameters.
    #[must_use]
    pub fn freeze_row(&self, r: &Row) -> Row {
        let mut r = self.row_contents(r);
        r.raise = r.raise.map(|t| Box::new(self.freeze(&t)));
        for (_, args) in &mut r.effects {
            *args = args.iter().map(|t| self.freeze(t)).collect();
        }
        r
    }
}
