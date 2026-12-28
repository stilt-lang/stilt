//! The diagnostics of each body, in every phase, and those of a program.

use stilt_db::{Db, Program, SourceFile};
use stilt_diag::Diagnostic;
use stilt_hir::decls::{Lookup, QueriedOnce};
use stilt_hir::hir::{GenericId, LocalId};
use stilt_hir::{FileDiagnostic, body_starts, header_limits, module_body};

use super::owned::{bounds_given, owns_signature};
use super::{
    Inference, body_count, body_limits, body_owner, generic_name, implicit_effects, infer_body,
    module_info, reported, scope, text,
};
use crate::accept::accepted_in;
use crate::analyses::implicit::{self, Key};
use crate::analyses::{self, SigInfo, unsafe_limit};
use crate::infer::Raised;
use crate::owners::BodyOwner;
use crate::reflects::queries::{reflect_errors, reflect_summary, summary_in};
use crate::tast::{Block, Code, Definition, TypedBody};
use crate::ty::Ty;

/// What checking a body found, which stays when an engine forgets its typed body
/// (goal bounded-cache).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Checked {
    /// The diagnostics of every phase.
    diagnostics: Vec<Diagnostic>,
    /// What the body raises into its function's own row (errors.rows-that-lack-a-raise).
    pub(super) raised: Raised,
}

/// What checking the body `index` of a program's file finds, against the declarations as they
/// are written.
#[salsa::tracked(returns(ref))]
pub(super) fn checked(db: &dyn Db, program: Program, file: SourceFile, index: u32) -> Checked {
    let inference = infer_body(db, program, file, index);
    let decls = QueriedOnce::new(db, program);
    Checked {
        diagnostics: diagnose(db, program, (file, index), &decls, (inference, true)),
        raised: inference.raised.clone(),
    }
}

/// The diagnostics of the body `index` of a program's file: its type errors, and then those of
/// the later phases (errors.phases). Their positions are relative to the body's start, but
/// for the notes that show a macro's template.
pub fn body_diagnostics(
    db: &dyn Db,
    program: Program,
    file: SourceFile,
    index: u32,
) -> &[Diagnostic] {
    &checked(db, program, file, index).diagnostics
}

/// The diagnostics of the body `index`, which `inference` type checked against `decls`: the
/// declarations as they are written, if `written`.
pub(super) fn diagnose(
    db: &dyn Db,
    program: Program,
    (file, index): (SourceFile, u32),
    decls: &dyn Lookup,
    (inference, written): (&Inference, bool),
) -> Vec<Diagnostic> {
    let mut found = inference.diagnostics.clone();
    if let Definition::Code(Code::Block(block)) = &inference.body.code
        && is_analysed(db, program, (file, index))
    {
        let body = (&inference.body, block, written);
        found.extend(later(db, program, (file, index), decls, body));
    }
    // An error at a macro's use that its template's own tokens put there names the macro and
    // shows the template (macros.errors-in-expansions).
    let expansions = &module_body(db, program, file, index).expansions;
    if expansions.is_empty() {
        return found;
    }
    found
        .into_iter()
        .map(|d| stilt_hir::hir::noted(expansions, d))
        .collect()
}

/// Whether the later phases check the body `index`: they check functions, tests and doc examples,
/// not constants' values.
fn is_analysed(db: &dyn Db, program: Program, (file, index): (SourceFile, u32)) -> bool {
    let owner = body_owner(db, program, file, index);
    match owner {
        BodyOwner::Fn { .. } => owner.key(module_info(db, program, file).name).is_some(),
        BodyOwner::Test | BodyOwner::Example => true,
        BodyOwner::Const(..) => false,
    }
}

/// The errors of phase 2 of a typed body of the body `index`, whose code is `block`, or the
/// warnings of phase 3. The body is the one that [`infer_body`] gives, if `written`.
fn later(
    db: &dyn Db,
    program: Program,
    (file, index): (SourceFile, u32),
    decls: &dyn Lookup,
    (body, block, written): (&TypedBody, &Block, bool),
) -> Vec<Diagnostic> {
    let module = module_info(db, program, file);
    let owner = body_owner(db, program, file, index);
    let names = |id: &GenericId| *generic_name(db, program, id.clone());
    let hir = module_body(db, program, file, index);
    let text = || text::body_text(db, program, file, index);
    let line = |at| text::line_of(db, program, file, index, at);
    let param = |v: &LocalId| {
        let local = &hir.locals[v.0 as usize];
        (local.name, local.at)
    };
    let sig = SigInfo {
        names: &names,
        params: hir.params.iter().map(param).collect(),
        bounds: bounds_given(owner),
        spans: hir.signature.as_ref().filter(|_| owns_signature(owner)),
        module: &module.name,
        imports: &module.imports,
        raise_broken: matches!(owner, BodyOwner::Fn { signature, .. }
            if matches!(signature.row.raise.as_deref(), Some(stilt_hir::hir::Ty::Error))),
        text: &text,
        line: &line,
        block_end: hir.signature.as_ref().map(|s| s.end),
        projection: matches!(owner, BodyOwner::Fn { signature, .. } if signature.projection),
        analysed: &hir.analysed,
    };
    let key = owner.key(module.name);
    let limited = limited(db, program, (file, index), key.as_ref());
    // The sites, and the proofs they read (facts.verification), only where a limit, a `when` or
    // a call of `Lazy.new` checks them.
    // A value of a function type with limits is checked where it is made too.
    let when = implicit::locks::checks(block) || implicit::makes_limited_values(body);
    let sites = limited.is_some() || when;
    let proved = (sites && !written).then(|| accepted_in(db, program, (file, index), body));
    let scope = sites.then(|| {
        let scope = scope(db, program, file, index, key.as_ref());
        match &proved {
            Some(accepted) => implicit::Scope {
                body,
                accepted,
                ..scope
            },
            None => scope,
        }
    });
    let limits = limited.as_ref().zip(scope.as_ref());
    let effects = when.then(|| implicit_effects(db, program));
    let held = effects.zip(scope.as_ref());
    let reflected = if written {
        let summary = reflect_summary(db, program, file, index);
        reflect_errors(db, program, file, summary.as_ref())
    } else {
        let summary = summary_in(db, program, (file, index), body);
        reflect_errors(db, program, file, summary.as_ref())
    };
    let later = analyses::check(decls, &sig, body, block, limits, held, reflected);
    let header = header_limits(db, program, file);
    unsafe_limit::with_errors(later, owner, header, hir)
}

/// What limits the body `index`, if a `without` limits its function, whose item is `key`.
fn limited<'a>(
    db: &'a dyn Db,
    program: Program,
    (file, index): (SourceFile, u32),
    key: Option<&'a Key>,
) -> Option<implicit::Limited<'a>> {
    let module = module_info(db, program, file);
    let owner = body_owner(db, program, file, index);
    let BodyOwner::Fn {
        name, signature, ..
    } = owner
    else {
        return None;
    };
    body_limits(module, owner).any().then(|| implicit::Limited {
        module: &module.name,
        function: name,
        key,
        header: header_limits(db, program, file),
        own: &module_body(db, program, file, index).limits,
        raises_str: signature
            .row
            .raise
            .as_deref()
            .is_some_and(|e| Ty::from_hir(e, None) == Ty::str()),
        effects: implicit_effects(db, program),
    })
}

/// The diagnostics of a program: the syntax errors of its parts, those of its manifests, of its
/// names and declarations, of type checking and of the later phases, and its warnings, its
/// duplicate bodies among them (docs.duplicate-bodies), but for those that a part with a syntax
/// error holds back (errors.part-reports) and those of its fetched packages
/// (packages.dependencies-with-errors). They are sorted by file, position and code, and their fixes
/// are tidied against their files.
#[salsa::tracked(returns(ref))]
pub fn check(db: &dyn Db, program: Program) -> Vec<FileDiagnostic> {
    let mut all = stilt_hir::check(db, program).clone();
    let files = stilt_db::reported_files(db, program);
    all.extend(crate::packages::diagnostics(db, program).iter().cloned());
    for &file in files {
        let syntax = stilt_db::syntax_errors(db, file);
        let starts = body_starts(db, program, file);
        for index in 0..body_count(db, program, file) {
            let start = starts[index as usize];
            all.extend(
                reported(db, program, file, index)
                    .iter()
                    .map(|d| d.clone().shifted(start))
                    .filter(|d| !syntax.holds_back(d))
                    .map(|diagnostic| FileDiagnostic { file, diagnostic }),
            );
        }
    }
    all.extend(
        crate::copies::warnings(db, program, files)
            .into_iter()
            .filter(|d| !stilt_db::syntax_errors(db, d.file).holds_back(&d.diagnostic)),
    );
    all.sort_by(|a, b| {
        let key = |d: &FileDiagnostic| {
            (
                d.file.path(db),
                d.diagnostic.range.start(),
                d.diagnostic.code,
            )
        };
        key(a).cmp(&key(b))
    });
    for d in all.iter_mut().filter(|d| !d.diagnostic.fixes.is_empty()) {
        if let Ok(text) = std::str::from_utf8(d.file.bytes(db)) {
            d.diagnostic = d.diagnostic.clone().tidied(text);
        }
    }
    all
}
