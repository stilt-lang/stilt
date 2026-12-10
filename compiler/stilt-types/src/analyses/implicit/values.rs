//! facts.limited-function-values: a value of a function type that names limits is checked where it
//! is made. A closure literal whose final type names a limit `L` holds no site of `L` in its body,
//! no stored call open for `L`, and no call through a parameter of the function around it whose
//! type doesn't name `L`; a function named as a value whose type names `L` has neither the fact
//! `L` nor a stored call open for it. Each operation that breaks this is E0204, at the operation in
//! the closure's body or at the function's name, and its message names the type that holds the
//! limit. A call through one of the closure's own parameters counts for nothing, since whoever
//! calls the value gives its argument. Operations on one line beyond one limit are one E0204, at the first of them.

use stilt_diag::{Diagnostic, codes};
use stilt_hir::hir::{Limits, LocalId, Name};
use stilt_syntax::{TextRange, TextSize};

use super::descent::bound;
use super::limits::{cause, named, verb};
use super::stored::made;
use super::{Effect, Effects, Key, Site, Source, walk_code};
use crate::tast::{Code, ExprKind};
use crate::ty::Ty;

/// A value of a function type that names limits, where it is made.
#[derive(Clone, Debug)]
pub(crate) struct LimitedValue {
    /// The closure literal, or the name of the function given as the value.
    at: TextRange,
    /// A closure literal's body, whose operations are checked.
    body: Option<TextRange>,
    /// The limits its type names.
    limits: Limits,
    /// A closure literal's own parameters, whose arguments its caller gives, so that calls through
    /// them count for nothing.
    params: Vec<LocalId>,
    /// Its type, which messages name.
    ty: Ty,
}

/// The values of function types with limits that a body's code makes: its closure literals and
/// the functions it names as values (facts.limited-function-values).
pub(crate) fn limited_values(code: &Code) -> Vec<LimitedValue> {
    let mut found = Vec::new();
    walk_code(code, &mut |_| {}, &mut |e| {
        let Ty::Fn(f) = &e.ty else {
            return;
        };
        let limits = f.limits.known();
        let (body, params) = match &e.kind {
            ExprKind::Closure(params, body) => {
                (Some(body.at), params.iter().flat_map(bound).collect())
            }
            ExprKind::Callee(..) => (None, Vec::new()),
            _ => return,
        };
        if limits.any() {
            found.push(LimitedValue {
                at: e.at,
                body,
                limits,
                params,
                ty: e.ty.clone(),
            });
        }
    });
    found
}

/// Whether a body makes a value of a function type with limits.
pub(crate) fn makes_limited_values(body: &crate::tast::TypedBody) -> bool {
    match &body.code {
        crate::tast::Definition::Code(code) => !limited_values(code).is_empty(),
        _ => false,
    }
}

/// What a check of a body's limited values needs: its module, whose items messages name without
/// it, its own item, the program's implicit effects and stored calls, how its signature shows a
/// type, and the line of an offset.
pub(crate) struct ValueCheck<'a> {
    pub(crate) module: Name,
    pub(crate) caller: Option<&'a Key>,
    pub(crate) effects: &'a Effects,
    pub(crate) show: &'a dyn Fn(&Ty) -> String,
    pub(crate) line: &'a dyn Fn(TextSize) -> u32,
}

/// The errors of the values of function types with limits that a body makes, given its sites.
pub(crate) fn value_errors(
    cx: &ValueCheck<'_>,
    values: &[LimitedValue],
    sites: &[Site],
) -> Vec<Diagnostic> {
    let mut ordered: Vec<&Site> = sites.iter().collect();
    ordered.sort_by_key(|s| s.at.start());
    let mut found = Vec::new();
    for v in values {
        let holder = match v.body {
            Some(_) => format!("the closure's type `{}`", (cx.show)(&v.ty)),
            None => format!("its type here, `{}`,", (cx.show)(&v.ty)),
        };
        for effect in Effect::INFERRED.into_iter().filter(|e| e.limited(v.limits)) {
            let checked = ordered
                .iter()
                .filter(|s| checks(v, values, s, effect))
                .filter_map(|s| beyond(cx, effect, s, &holder).map(|m| (s.at, m)));
            found.extend(merged(cx, effect, checked));
        }
    }
    found
}

/// Whether the value `v` answers for the site `s` beyond `effect`: a closure for each operation
/// of its body but those of a closure inside it that holds the same limit, which answers for them
/// itself, and a function's name for its own site.
fn checks(v: &LimitedValue, values: &[LimitedValue], s: &Site, effect: Effect) -> bool {
    let Some(body) = v.body else {
        return s.at == v.at && !s.called;
    };
    let inner = |w: &LimitedValue| {
        w.body.is_some_and(|b| {
            b != body
                && body.contains_range(b)
                && b.contains_range(s.at)
                && effect.limited(w.limits)
        })
    };
    // A call through the closure's own parameter runs what its caller gives.
    let own = s
        .stored
        .as_ref()
        .and_then(|c| c.local)
        .is_some_and(|l| v.params.contains(&l));
    body.contains_range(s.at) && !own && !values.iter().any(inner)
}

/// The message of the site `s` beyond `effect`, whose limit `holder` names: an operation that
/// has the effect, itself or through what it names, or a call through a function value whose
/// type doesn't name the limit.
fn beyond(cx: &ValueCheck<'_>, effect: Effect, s: &Site, holder: &str) -> Option<String> {
    let limit = format!("`without {}`", effect.word());
    if let Some(source) = s.source(effect, cx.effects, cx.caller) {
        let what = match source {
            Source::Own(fact) => format!("{} {}", fact.this, verb(effect)),
            Source::Named(key) => named(cx.module, cx.effects, effect, key),
            group @ Source::Group(..) => cause(cx.module, cx.effects, effect, group),
        };
        return Some(format!("{what}, but {holder} says {limit}"));
    }
    let open = |what: String| {
        format!(
            "{what} may {}, since its type doesn't say {limit}, but {holder} does",
            base(effect)
        )
    };
    if let Some(call) = s.stored.as_ref().filter(|c| !effect.limited(c.limits)) {
        return Some(open(call.fact.this.clone()));
    }
    s.names.iter().find_map(|key| {
        let (_, origin, fact) = cx.effects.open_call(key, effect)?;
        Some(open(made(cx.module, key, origin, fact)))
    })
}

/// What code that has `effect` does, after "may".
fn base(effect: Effect) -> String {
    match effect {
        Effect::Panic => "panic".to_owned(),
        Effect::Overflow => "overflow".to_owned(),
        Effect::Alloc => "allocate".to_owned(),
        Effect::Div => "not end".to_owned(),
        Effect::Copy => "copy a shared value".to_owned(),
        Effect::Locks => "hold shared values".to_owned(),
        Effect::Capability(c) => format!("use `{}`", c.text()),
    }
}

/// One error for each line whose sites go beyond `effect`, at the first of them, which names the
/// others (facts.without).
fn merged(
    cx: &ValueCheck<'_>,
    effect: Effect,
    checked: impl Iterator<Item = (TextRange, String)>,
) -> Vec<Diagnostic> {
    let mut lines: Vec<(u32, Diagnostic)> = Vec::new();
    for (at, message) in checked {
        let line = (cx.line)(at.start());
        if let Some((_, d)) = lines.iter_mut().find(|(l, _)| *l == line) {
            let note = format!("also beyond `without {}`", effect.word());
            *d = d.clone().with_note(at, note);
            continue;
        }
        let d = Diagnostic::new(codes::E0204, at, message).with_help(HELP);
        lines.push((line, d));
    }
    lines.into_iter().map(|(_, d)| d).collect()
}

/// What a value of a function type with limits promises, and how to keep it (facts.limited-function-values).
const HELP: &str = "A value of a function type with limits stays within them for all that its \
     call runs, since its caller relies on them. Keep the code within the limit, or give the \
     value a type without it.";
