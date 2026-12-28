//! Constants that refer to each other in a cycle (declarations.constant-cycles).

use std::collections::{BTreeSet, HashMap};

use stilt_db::{Db, Program, SourceFile};
use stilt_pkg::edition::yields;

use crate::Anchor;
use crate::decls::{MemberInfo, MemberKindInfo, declarations};
use crate::hir::walk::{Visitor, walk_body, walk_expr, walk_pat};
use crate::hir::{
    Body, DeclKind, Expr, ExprKind, Fallback, Ident, Item, ItemHir, MemberKind, MemberOwner, Name,
    Pat, PatKind, TraitRef, Ty, TypeRef,
};
use crate::lower::resolve_module;
use crate::scope::def_map;

/// A constant: one of a module, one that a type's inherent impl blocks declare, or one that the
/// impl of a trait, first, for a type, second, holds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Constant {
    Global(Item),
    Assoc(Item, Name),
    OfImpl(Item, Item, Name),
}

/// A constant that has a value, with the constants its value names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Valued {
    key: Constant,
    /// Where its name is: the item, and the member of an impl block.
    item: u32,
    member: Option<u32>,
    named: Vec<Constant>,
}

impl Valued {
    fn anchor(&self) -> Anchor {
        match self.member {
            None => Anchor::Name(self.item),
            Some(j) => Anchor::Member(self.item, j),
        }
    }
}

/// The constants of a file's module that have values, in source order, with the constants
/// each one's value names, as type checking finds them.
#[salsa::tracked(returns(ref))]
pub(crate) fn valued_constants(db: &dyn Db, program: Program, file: SourceFile) -> Vec<Valued> {
    let resolution = resolve_module(db, program, file);
    let decls = declarations(db, program);
    let module = &resolution.module;
    let edition = stilt_db::edition_of(db, program, file);
    let named = |index: crate::hir::BodyIndex| {
        let body = &resolution.bodies[index.0 as usize];
        let mut found = Names {
            decls,
            module: module.name,
            edition,
            body,
            found: Vec::new(),
        };
        walk_body(&mut found, body);
        found.found
    };
    let mut valued = Vec::new();
    for (i, item) in (0..).zip(&module.items) {
        match item {
            ItemHir::Decl(decl) => {
                if let DeclKind::Const(c) = &decl.kind {
                    let key = Constant::Global(Item {
                        home: module.name,
                        name: c.name,
                    });
                    valued.push(Valued {
                        key,
                        item: i,
                        member: None,
                        named: named(c.value),
                    });
                }
            }
            ItemHir::Impl(block) => {
                let Ty::Con(owner, _) = &block.self_ty else {
                    continue;
                };
                for (j, member) in (0..).zip(&block.members) {
                    if let MemberKind::Const(c) = &member.kind {
                        let owner = owner.clone();
                        let key = match &block.trait_ref {
                            Some(TraitRef::Trait(t, _)) => {
                                Constant::OfImpl(t.clone(), owner, c.name)
                            }
                            Some(TraitRef::Error) => continue,
                            None => Constant::Assoc(owner, c.name),
                        };
                        valued.push(Valued {
                            key,
                            item: i,
                            member: Some(j),
                            named: named(c.value),
                        });
                    }
                }
            }
            ItemHir::Use => {}
        }
    }
    valued
}

/// The constants that a body of `module` names.
struct Names<'a> {
    decls: &'a crate::decls::Declarations,
    module: Name,
    edition: &'static str,
    body: &'a Body,
    found: Vec<Constant>,
}

impl Names<'_> {
    /// A constant of a type, named as `Type.NAME`: one of its inherent impls
    /// (declarations.impl-constants) that the body sees (program.visibility), or else one of a trait
    /// impl, which its trait's constant names (traits.trait-constants), so that a constant the trait
    /// doesn't declare, E0306, is no member.
    fn member(&mut self, ty: &TypeRef, ident: &Ident) {
        let Ty::Con(item, _) = &ty.ty else { return };
        let name = ident.name;
        let own = item.home == self.module || self.body.writes_for(ident.at, item.home);
        let inherent = (self.decls.inherent_members(item).iter())
            .find(|m| m.name == name && (own || m.is_pub));
        if inherent.is_some_and(|m| m.kind == MemberKindInfo::Constant) {
            (self.found).push(Constant::Assoc(item.clone(), name));
        }
        // One that a release added yields to a trait's (editions.added-methods).
        if inherent.is_some() && !yields(self.edition, (&item.home, &item.name), &name) {
            return;
        }
        let constant = |members: &[MemberInfo]| {
            members
                .iter()
                .any(|m| m.name == name && m.kind == MemberKindInfo::Constant)
        };
        let declared = |t: &crate::hir::Item| {
            self.decls
                .traits
                .get(t)
                .is_some_and(|info| info.methods.iter().any(|m| m.name == name))
        };
        let mut of_traits: Vec<Constant> = (self.decls.trait_impls.iter())
            .filter(|((t, owner), imp)| owner == item && constant(&imp.members) && declared(t))
            .map(|((t, owner), _)| Constant::OfImpl(t.clone(), owner.clone(), name))
            .collect();
        of_traits.sort();
        self.found.extend(of_traits);
    }
}

impl Visitor for Names<'_> {
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Const(item) => self.found.push(Constant::Global(item.clone())),
            ExprKind::Member(MemberOwner::Type(ty), name) => self.member(ty, name),
            _ => walk_expr(self, e),
        }
    }

    fn pat(&mut self, p: &Pat) {
        match &p.kind {
            PatKind::Const(item) => self.found.push(Constant::Global(item.clone())),
            PatKind::AssocConst(ty, name) => self.member(ty, name),
            // A constant's value holds a pattern only in an error
            // (declarations.constant-expressions), so the name is read as it is in scope.
            PatKind::Bare(_, _, fallback) => {
                if let Fallback::Const(item) = &**fallback {
                    self.found.push(Constant::Global(item.clone()));
                }
                walk_pat(self, p);
            }
            _ => walk_pat(self, p),
        }
    }
}

/// A group of constants in a cycle, reported at the name of its last constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConstCycle {
    pub(crate) file: SourceFile,
    pub(crate) at: Anchor,
}

/// declarations.constant-cycles: constants that refer to each other in a cycle. Each cycle is
/// reported once, at the name of its last constant (errors.primary-spans).
#[salsa::tracked(returns(ref))]
pub(crate) fn constant_cycles(db: &dyn Db, program: Program) -> Vec<ConstCycle> {
    let map = def_map(db, program);
    let mut modules: Vec<_> = map.modules.iter().filter(|m| !m.std).collect();
    modules.sort_by_key(|a| a.name);
    // Of two constants with the same name, only the first is the one names refer to.
    let mut constants: Vec<(SourceFile, &str, &Valued)> = Vec::new();
    for m in modules {
        for v in valued_constants(db, program, m.file) {
            if !constants.iter().any(|(_, _, c)| c.key == v.key) {
                constants.push((m.file, m.file.path(db), v));
            }
        }
    }
    let refers: HashMap<&Constant, &[Constant]> = constants
        .iter()
        .map(|(_, _, c)| (&c.key, c.named.as_slice()))
        .collect();
    let reach = |key: &Constant| {
        let mut seen = BTreeSet::new();
        let mut pending: Vec<&Constant> =
            refers.get(key).into_iter().flat_map(|n| n.iter()).collect();
        while let Some(k) = pending.pop() {
            if seen.insert(k.clone()) {
                pending.extend(refers.get(k).into_iter().flat_map(|n| n.iter()));
            }
        }
        seen
    };
    let reaches: HashMap<&Constant, BTreeSet<Constant>> = constants
        .iter()
        .map(|(_, _, c)| (&c.key, reach(&c.key)))
        .collect();
    let mut cyclic: Vec<_> = constants
        .iter()
        .filter(|(_, _, c)| reaches[&c.key].contains(&c.key))
        .collect();
    let mut cycles = Vec::new();
    while let Some(&&(_, _, first)) = cyclic.first() {
        let together = |c: &Valued| {
            reaches[&first.key].contains(&c.key) && reaches[&c.key].contains(&first.key)
        };
        let (group, others): (Vec<_>, Vec<_>) = cyclic
            .into_iter()
            .partition(|(_, _, c)| c.key == first.key || together(c));
        cyclic = others;
        if let Some((file, _, last)) = group
            .into_iter()
            .max_by(|(_, a, x), (_, b, y)| (a, x.item, x.member).cmp(&(b, y.item, y.member)))
        {
            cycles.push(ConstCycle {
                file: *file,
                at: last.anchor(),
            });
        }
    }
    cycles
}
