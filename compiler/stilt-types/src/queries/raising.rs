//! The rows that lack a raise, and what each body reports once those rows raise the error type
//! (errors.rows-that-lack-a-raise). A program where no body has a diagnostic asks for none of it.

#![allow(
    clippy::needless_pass_by_value,
    reason = "a query takes its key by value"
)]

use std::collections::{BTreeMap, BTreeSet};

use stilt_db::{Db, Program, SourceFile};
use stilt_diag::Diagnostic;
use stilt_hir::decls::{
    EffectInfo, FnSig, ImplInfo, KeptOut, Lookup, MemberInfo, QueriedOnce, TraitInfo, TypeInfo,
    VariantInfo,
};
use stilt_hir::def_map;
use stilt_hir::hir::{Item, Name, Ty};

use super::diagnostics::diagnose;
use super::{body_count, body_diagnostics, body_owner, infer_against, infer_body, module_info};
use crate::infer::Raised;
use crate::owners::{BodyOwner, Place};

/// A row that a function's signature writes.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Row {
    /// A function's.
    Function(Item),
    /// An inherent member's, by its type constructor and name.
    Member(Item, Name),
    /// A trait's method's, by its trait and name.
    Trait(Item, Name),
}

/// Rows that lack a raise.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Rows {
    functions: BTreeSet<Item>,
    members: BTreeMap<Item, BTreeSet<Name>>,
    traits: BTreeMap<Item, BTreeSet<Name>>,
}

impl Rows {
    /// Adds a row, and tells whether it is a new one.
    fn add(&mut self, row: Row) -> bool {
        match row {
            Row::Function(item) => self.functions.insert(item),
            Row::Member(item, name) => self.members.entry(item).or_default().insert(name),
            Row::Trait(item, name) => self.traits.entry(item).or_default().insert(name),
        }
    }
}

/// [`Rows`], as a query takes them.
#[salsa::interned]
struct RowSet<'db> {
    #[returns(ref)]
    rows: Rows,
}

/// The signature, whose row also raises the error type.
fn raising(sig: &FnSig) -> FnSig {
    let mut sig = sig.clone();
    sig.row.raise = Some(Box::new(Ty::Error));
    sig
}

#[salsa::tracked(returns(ref))]
fn raising_function(db: &dyn Db, program: Program, item: Item) -> Option<FnSig> {
    let written = QueriedOnce::new(db, program);
    written.function(&item).map(raising)
}

#[salsa::tracked(returns(ref))]
fn raising_members<'db>(
    db: &'db dyn Db,
    program: Program,
    owner: Item,
    rows: RowSet<'db>,
) -> Vec<MemberInfo> {
    let mut members = QueriedOnce::new(db, program)
        .inherent_members(&owner)
        .to_vec();
    let names = rows.rows(db).members.get(&owner);
    for m in &mut members {
        if names.is_some_and(|names| names.contains(&m.name)) {
            m.signature = raising(&m.signature);
        }
    }
    members
}

#[salsa::tracked(returns(ref))]
fn raising_trait<'db>(
    db: &'db dyn Db,
    program: Program,
    item: Item,
    rows: RowSet<'db>,
) -> Option<TraitInfo> {
    let mut info = QueriedOnce::new(db, program).trait_info(&item)?.clone();
    let names = rows.rows(db).traits.get(&item);
    for m in &mut info.methods {
        if names.is_some_and(|names| names.contains(&m.name)) {
            m.signature = raising(&m.signature);
        }
    }
    Some(info)
}

/// The declarations of a program, where each of `rows` raises the error type.
struct Raising<'db> {
    db: &'db dyn Db,
    program: Program,
    written: QueriedOnce<'db>,
    rows: RowSet<'db>,
}

impl Lookup for Raising<'_> {
    fn type_info(&self, item: &Item) -> Option<&TypeInfo> {
        self.written.type_info(item)
    }

    fn variant(&self, item: &Item) -> Option<&VariantInfo> {
        self.written.variant(item)
    }

    fn function(&self, item: &Item) -> Option<&FnSig> {
        if self.rows.rows(self.db).functions.contains(item) {
            return raising_function(self.db, self.program, item.clone()).as_ref();
        }
        self.written.function(item)
    }

    fn constant(&self, item: &Item) -> Option<&Ty> {
        self.written.constant(item)
    }

    fn trait_info(&self, item: &Item) -> Option<&TraitInfo> {
        if self.rows.rows(self.db).traits.contains_key(item) {
            return raising_trait(self.db, self.program, item.clone(), self.rows).as_ref();
        }
        self.written.trait_info(item)
    }

    fn effect_info(&self, item: &Item) -> Option<&EffectInfo> {
        self.written.effect_info(item)
    }

    fn trait_impl(&self, trait_item: &Item, owner: &Item) -> Option<&ImplInfo> {
        self.written.trait_impl(trait_item, owner)
    }

    fn inherent_members(&self, owner: &Item) -> &[MemberInfo] {
        if self.rows.rows(self.db).members.contains_key(owner) {
            return raising_members(self.db, self.program, owner.clone(), self.rows);
        }
        self.written.inherent_members(owner)
    }

    fn module_traits(&self, module: &str) -> &[Item] {
        self.written.module_traits(module)
    }

    fn broken(&self) -> &[(Option<Item>, Name)] {
        self.written.broken()
    }

    fn kept_out(&self) -> &[KeptOut] {
        self.written.kept_out()
    }
}

/// The row that lacks a raise because the body `index` raises, which calls of its function are
/// checked against. A trait's method raises too where an impl's method names a `raise`.
fn row_of(
    db: &dyn Db,
    program: Program,
    (file, index): (SourceFile, u32),
    raised: &Raised,
) -> Option<Row> {
    let BodyOwner::Fn {
        name,
        signature,
        place,
        ..
    } = body_owner(db, program, file, index)
    else {
        return None;
    };
    let named = signature.row.raise.is_some();
    let own = raised.raises && !named;
    match place {
        Place::Module => own.then(|| {
            let home = module_info(db, program, file).name;
            Row::Function(Item { home, name: *name })
        }),
        Place::Impl {
            trait_item: None,
            owner,
        } => owner.clone().filter(|_| own).map(|o| Row::Member(o, *name)),
        Place::Impl {
            trait_item: Some(t),
            owner: Some(_),
        } => ((raised.raises || named)
            && names_no_raise(db, program, (t, *name))
            && declares(db, program, file, t))
        .then(|| Row::Trait(t.clone(), *name)),
        Place::Impl { owner: None, .. } => None,
        Place::Trait(t) => ((raised.raises || named) && names_no_raise(db, program, (t, *name)))
            .then(|| Row::Trait(t.clone(), *name)),
    }
}

/// Whether a trait declares a method whose row names no `raise`.
fn names_no_raise(db: &dyn Db, program: Program, (t, name): (&Item, Name)) -> bool {
    let decls = QueriedOnce::new(db, program);
    let info = decls.trait_info(t);
    info.and_then(|info| info.methods.iter().find(|m| m.name == name))
        .is_some_and(|m| m.signature.row.raise.is_none())
}

/// Whether the package of `file` declares the trait, whose rows it could then change.
fn declares(db: &dyn Db, program: Program, file: SourceFile, t: &Item) -> bool {
    let package = |file| stilt_db::package_of(db, program, file);
    let modules = &def_map(db, program).modules;
    modules
        .iter()
        .any(|m| m.name == t.home && !m.std && package(m.file) == package(file))
}

/// The row that lacks a raise by the check of the body `index` against the rows as they are
/// written.
#[salsa::tracked(returns(ref))]
fn lacking(db: &dyn Db, program: Program, file: SourceFile, index: u32) -> Option<Row> {
    let raised = &infer_body(db, program, file, index).raised;
    row_of(db, program, (file, index), raised)
}

/// What checking a body again finds.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Again {
    diagnostics: Vec<Diagnostic>,
    lacking: Option<Row>,
}

/// The check of the body `index` where `rows` raise the error type.
#[salsa::tracked(returns(ref))]
fn again<'db>(
    db: &'db dyn Db,
    program: Program,
    file: SourceFile,
    index: u32,
    rows: RowSet<'db>,
) -> Again {
    let at = (file, index);
    let kept = infer_body(db, program, file, index).raised.error.as_deref();
    let decls = Raising {
        db,
        program,
        written: QueriedOnce::new(db, program),
        rows,
    };
    let inference = infer_against(db, program, at, (&decls, kept));
    Again {
        diagnostics: diagnose(db, program, at, &decls, (&inference, false)),
        lacking: row_of(db, program, at, &inference.raised),
    }
}

/// The rows of the program that lack a raise: those that the check against the rows as they are
/// written finds, and then those that checking again, where they raise the error type, finds,
/// until no more are found.
#[salsa::tracked]
fn lacking_rows(db: &dyn Db, program: Program) -> RowSet<'_> {
    let bodies: Vec<(SourceFile, u32)> = program
        .files(db)
        .iter()
        .flat_map(|&file| (0..body_count(db, program, file)).map(move |i| (file, i)))
        .collect();
    let mut rows = Rows::default();
    let mut more = false;
    for &(file, index) in &bodies {
        if let Some(row) = lacking(db, program, file, index) {
            more |= rows.add(row.clone());
        }
    }
    while more {
        more = false;
        let known = RowSet::new(db, rows.clone());
        for &(file, index) in &bodies {
            if !body_diagnostics(db, program, file, index).is_empty()
                && let Some(row) = &again(db, program, file, index, known).lacking
            {
                more |= rows.add(row.clone());
            }
        }
    }
    RowSet::new(db, rows)
}

/// The diagnostics that the body `index` of a program's file reports: those of [`body_diagnostics`],
/// or, where a row lacks a raise, those of its last check (errors.rows-that-lack-a-raise).
pub(crate) fn reported(
    db: &dyn Db,
    program: Program,
    file: SourceFile,
    index: u32,
) -> &[Diagnostic] {
    let first = body_diagnostics(db, program, file, index);
    if first.is_empty() {
        return first;
    }
    let rows = lacking_rows(db, program);
    if *rows.rows(db) == Rows::default() {
        return first;
    }
    &again(db, program, file, index, *rows).diagnostics
}
