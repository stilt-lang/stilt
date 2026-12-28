//! The rows that lack a raise, and what each body reports once those rows raise the error type
//! (errors.rows-that-lack-a-raise). A program where no body has a diagnostic asks for none of it.

#![allow(
    clippy::needless_pass_by_value,
    reason = "a query takes its key by value"
)]

use std::collections::{BTreeMap, BTreeSet, HashMap};

use stilt_db::{Db, Program, SourceFile, parallel};
use stilt_diag::Diagnostic;
use stilt_hir::decls::{
    EffectInfo, FnSig, ImplInfo, KeptOut, Lookup, MemberInfo, QueriedOnce, TraitInfo, TypeInfo,
    VariantInfo,
};
use stilt_hir::hir::walk::{Visitor, walk_body, walk_expr};
use stilt_hir::hir::{Expr, ExprKind, Item, Name, Ty};
use stilt_hir::{def_map, module_body};

use super::diagnostics::{checked, diagnose};
use super::{body_count, body_diagnostics, body_owner, infer_against, module_info};
use crate::infer::Raised;
use crate::owners::{BodyOwner, Place};

/// A row that a function's signature writes.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Row {
    /// A function's.
    Function(Item),
    /// An inherent member's, by its type constructor and name.
    Member(Item, Name),
    /// A trait's method's, by its trait and name.
    Trait(Item, Name),
}

impl Row {
    /// The name of the row's function, which every body that uses it writes.
    fn name(&self) -> Name {
        match self {
            Row::Function(item) => item.name,
            Row::Member(_, name) | Row::Trait(_, name) => *name,
        }
    }
}

/// Rows that lack a raise, by the name of their function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Rows(HashMap<Name, BTreeSet<Row>>);

impl Rows {
    /// Adds a row, and tells whether it is a new one.
    fn add(&mut self, row: Row) -> bool {
        self.0.entry(row.name()).or_default().insert(row)
    }

    /// Those whose function is named one of `names`, in order.
    fn named(&self, names: &BTreeSet<Name>) -> Vec<Row> {
        let mut rows: Vec<Row> = names
            .iter()
            .filter_map(|name| self.0.get(name))
            .flatten()
            .cloned()
            .collect();
        rows.sort_unstable();
        rows
    }
}

/// The rows that a body is checked again with, as a query takes them.
#[salsa::interned]
struct RowSet<'db> {
    #[returns(ref)]
    rows: Vec<Row>,
}

/// The names of the functions, members and fields that a body writes, its macros' expansions
/// included. A body uses a function's row only where it names the function: the traits whose
/// methods an operator, a loop or a string calls are the standard library's, whose rows lack
/// nothing.
#[derive(Default)]
struct Names(BTreeSet<Name>);

impl Visitor for Names {
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Func(item) => self.0.insert(item.name),
            ExprKind::Field(_, name) | ExprKind::Member(_, name) => self.0.insert(name.name),
            _ => false,
        };
        walk_expr(self, e);
    }
}

fn names(db: &dyn Db, program: Program, file: SourceFile, index: u32) -> BTreeSet<Name> {
    let mut names = Names::default();
    walk_body(&mut names, module_body(db, program, file, index));
    names.0
}

/// The signature, whose row also raises the error type.
fn raising(sig: &FnSig) -> FnSig {
    let mut sig = sig.clone();
    sig.row.raise = Some(Box::new(Ty::Error));
    sig
}

/// The declarations of a program, where some rows raise the error type.
struct Raising<'db> {
    written: QueriedOnce<'db>,
    functions: BTreeMap<Item, FnSig>,
    members: BTreeMap<Item, Vec<MemberInfo>>,
    traits: BTreeMap<Item, TraitInfo>,
}

impl<'db> Raising<'db> {
    fn new(db: &'db dyn Db, program: Program, rows: &[Row]) -> Self {
        let written = QueriedOnce::new(db, program);
        let mut functions = BTreeMap::new();
        let mut members = BTreeMap::new();
        let mut traits = BTreeMap::new();
        for row in rows {
            match row {
                Row::Function(item) => {
                    if let Some(sig) = written.function(item) {
                        functions.insert(item.clone(), raising(sig));
                    }
                }
                Row::Member(owner, name) => {
                    let all: &mut Vec<MemberInfo> = members
                        .entry(owner.clone())
                        .or_insert_with(|| written.inherent_members(owner).to_vec());
                    for m in all.iter_mut().filter(|m| m.name == *name) {
                        m.signature = raising(&m.signature);
                    }
                }
                Row::Trait(item, name) => {
                    let Some(info) = written.trait_info(item) else {
                        continue;
                    };
                    let info: &mut TraitInfo =
                        traits.entry(item.clone()).or_insert_with(|| info.clone());
                    for m in info.methods.iter_mut().filter(|m| m.name == *name) {
                        m.signature = raising(&m.signature);
                    }
                }
            }
        }
        Raising {
            written,
            functions,
            members,
            traits,
        }
    }
}

impl Lookup for Raising<'_> {
    fn type_info(&self, item: &Item) -> Option<&TypeInfo> {
        self.written.type_info(item)
    }

    fn variant(&self, item: &Item) -> Option<&VariantInfo> {
        self.written.variant(item)
    }

    fn function(&self, item: &Item) -> Option<&FnSig> {
        (self.functions.get(item)).or_else(|| self.written.function(item))
    }

    fn constant(&self, item: &Item) -> Option<&Ty> {
        self.written.constant(item)
    }

    fn trait_info(&self, item: &Item) -> Option<&TraitInfo> {
        (self.traits.get(item)).or_else(|| self.written.trait_info(item))
    }

    fn effect_info(&self, item: &Item) -> Option<&EffectInfo> {
        self.written.effect_info(item)
    }

    fn trait_impl(&self, trait_item: &Item, owner: &Item) -> Option<&ImplInfo> {
        self.written.trait_impl(trait_item, owner)
    }

    fn inherent_members(&self, owner: &Item) -> &[MemberInfo] {
        (self.members.get(owner))
            .map_or_else(|| self.written.inherent_members(owner), Vec::as_slice)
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
/// written. It never reads the typed body, which an engine may have forgotten (goal bounded-cache).
fn lacking(db: &dyn Db, program: Program, file: SourceFile, index: u32) -> Option<Row> {
    let raised = &checked(db, program, file, index).raised;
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
    let kept = checked(db, program, file, index).raised.error.as_deref();
    let decls = Raising::new(db, program, rows.rows(db));
    let inference = infer_against(db, program, at, (&decls, kept));
    Again {
        diagnostics: diagnose(db, program, at, &decls, (&inference, false)),
        lacking: row_of(db, program, at, &inference.raised),
    }
}

/// A body to check again, with the rows it names that lack a raise.
type Recheck = (SourceFile, u32, Vec<Row>);

/// The rows of the program that lack a raise: those that the check against the rows as they are
/// written finds, and then those that checking again, where they raise the error type, finds,
/// until no more are found. Each round checks again the bodies with a diagnostic that name a row
/// that the last one found, and no others, since the rest would find the same. `ahead` is given
/// each round's bodies, and may check them first, across threads.
fn settled(db: &dyn Db, program: Program, ahead: impl Fn(&[Recheck])) -> Rows {
    let bodies = (program.files(db).iter())
        .flat_map(|&file| (0..body_count(db, program, file)).map(move |i| (file, i)));
    let mut rows = Rows::default();
    let mut new = BTreeSet::new();
    for (file, index) in bodies.clone() {
        if let Some(row) = lacking(db, program, file, index)
            && rows.add(row.clone())
        {
            new.insert(row.name());
        }
    }
    if new.is_empty() {
        return rows;
    }
    let found: Vec<(SourceFile, u32, BTreeSet<Name>)> = bodies
        .filter(|&(file, index)| !body_diagnostics(db, program, file, index).is_empty())
        .map(|(file, index)| (file, index, names(db, program, file, index)))
        .collect();
    let mut naming: HashMap<Name, Vec<usize>> = HashMap::new();
    for (i, (.., names)) in found.iter().enumerate() {
        for &name in names {
            naming.entry(name).or_default().push(i);
        }
    }
    while !new.is_empty() {
        let again_at: BTreeSet<usize> = (new.iter())
            .filter_map(|name| naming.get(name))
            .flatten()
            .copied()
            .collect();
        let round: Vec<Recheck> = (again_at.into_iter())
            .map(|i| &found[i])
            .map(|(file, index, names)| (*file, *index, rows.named(names)))
            .collect();
        ahead(&round);
        new.clear();
        for (file, index, with) in round {
            let found = again(db, program, file, index, RowSet::new(db, with));
            if let Some(row) = &found.lacking
                && rows.add(row.clone())
            {
                new.insert(row.name());
            }
        }
    }
    rows
}

#[salsa::tracked(returns(ref))]
fn lacking_rows(db: &dyn Db, program: Program) -> Rows {
    settled(db, program, |_| ())
}

/// Checks again, across threads, the bodies that [`lacking_rows`] then finds checked.
pub(crate) fn check_again_in_parallel<D: Db + Clone>(db: &D, program: Program) {
    settled(db, program, |round| {
        parallel::for_each(db, round, |db, (file, index, with)| {
            again(db, program, *file, *index, RowSet::new(db, with.clone()));
        });
    });
}

/// The diagnostics that the body `index` of a program's file reports: those of [`body_diagnostics`],
/// or, where it names a row that lacks a raise, those of its last check
/// (errors.rows-that-lack-a-raise).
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
    if rows.0.is_empty() {
        return first;
    }
    let with = rows.named(&names(db, program, file, index));
    if with.is_empty() {
        return first;
    }
    &again(db, program, file, index, RowSet::new(db, with)).diagnostics
}
