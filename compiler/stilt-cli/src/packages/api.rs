//! A package's API, as its check gives it when the package is the root of a program (versions.api):
//! its modules and their tiers, its `pub` items, members, trait members and visible trait impls by
//! their addresses, each with a signature written without the names of its generics and parameters
//! ([`signatures`]), and its limitable facts, those of its inferred facts that a `without` can name;
//! each `pub` effect with its operations, and each `pub` macro with its patterns or its signature;
//! what the package's own code needs a grant for (facts.own-capabilities); and whether it holds an
//! `unsafe` block (c.unsafe-in-api).

mod signatures;

use std::collections::{HashMap, HashSet};

use stilt_db::{Database, Program, SourceFile};
use stilt_hir::decls::{Declarations, MemberKindInfo, TypeDefInfo, TypeInfo};
use stilt_hir::hir::{Decl, DeclKind, Item, ItemHir, Name, Ty};
use stilt_hir::scope::{Kind, Value};
use stilt_ide::show::facts::SHOWN;
use stilt_mir::{Code, FnRef};
use stilt_pkg::api::{self, Api, Entry, MODULE, Place, TYPE, Taken, Takes, VALUE};
use stilt_types::packages::Need;

use signatures::{bounds, effect_shape, list, member, sig, ty};

/// The API of the root package of `program`, whose name is `name`, with each address as a program
/// that depends on the package names it: `name` for its module `main`, and `name.a.b` for its
/// module `a.b` (packages.modules-of-dependencies).
pub(crate) fn extract(db: &Database, program: Program, name: &str) -> Api {
    let files: Vec<SourceFile> = program
        .files(db)
        .iter()
        .copied()
        .filter(|&f| stilt_db::package_of(db, program, f) == 0)
        .collect();
    let decls = stilt_hir::decls::declarations(db, program);
    let code = &stilt_mir::bodies(db, program).code;
    let fact = |f: &FnRef| match code.get(f) {
        Some(&Code::Body(file, index)) => (
            limitable(db, program, file, index),
            open_stored(db, program, file, index),
        ),
        Some(Code::Native) | None => Facts::default(),
    };
    let mut out = Api::default();
    let mut modules = HashSet::new();
    for &file in &files {
        let Some(module) = stilt_hir::def_map(db, program)
            .of_file(file)
            .filter(|m| m.valid)
        else {
            continue;
        };
        modules.insert(module.name);
        let home = if &*module.name == "main" {
            name.to_owned()
        } else {
            format!("{name}.{}", module.name)
        };
        out.entries.insert(
            place(home.clone(), MODULE),
            item(
                api::Kind::Module,
                stilt_types::facts::tier(db, program, file).into(),
            ),
        );
        let scope = &stilt_hir::module_scope(db, program, file).scope;
        for (name, e) in scope.types.iter().filter(|(_, e)| e.is_pub) {
            let it = Item {
                home: module.name,
                name: *name,
            };
            types(&mut out, decls, (&home, &it), e.kind, &fact);
        }
        values(&mut out, (db, program, file), (&home, module.name), &fact);
    }
    impls(&mut out, decls, (&modules, name), &fact);
    own_code(db, program, &mut out);
    out
}

/// The functions, constants and macros of the module `module` of `file`, whose items' addresses
/// start with `home`.
fn values(
    out: &mut Api,
    (db, program, file): (&Database, Program, SourceFile),
    (home, module): (&str, Name),
    fact: &dyn Fn(&FnRef) -> Facts,
) {
    for (name, v) in &stilt_hir::module_scope(db, program, file).scope.values {
        let Value::Item(e) = v else { continue };
        if !e.is_pub {
            continue;
        }
        let it = Item {
            home: module,
            name: *name,
        };
        if matches!(e.kind, Kind::Const | Kind::Variant) {
            out.values.insert(format!("{home}.{name}"));
        }
        if let Some(shape) = value_shape(db, program, (file, &it), e.kind) {
            // A macro runs as the program is built, so no `without` of a caller limits it.
            let proc = e.kind == Kind::Proc;
            let facts = (!proc).then(|| fact(&FnRef::Function(it.clone())));
            let entry = with(item(api::Kind::Item, shape), facts.unwrap_or_default());
            out.entries
                .insert(place(format!("{home}.{name}"), VALUE), entry);
        }
    }
}

/// The shape of the `pub` value item `it` of `file`, of kind `kind`: a function's or a
/// constant's signature, a pattern macro's patterns, or a procedural macro's signature, what its
/// uses give it and what they make of its result, while what it expands to is its body
/// (macros.procedural-declarations).
fn value_shape(
    db: &Database,
    program: Program,
    (file, it): (SourceFile, &Item),
    kind: Kind,
) -> Option<String> {
    let decls = stilt_hir::decls::declarations(db, program);
    match kind {
        Kind::Fn => decls.functions.get(it).map(sig),
        Kind::Const => decls.constants.get(it).map(ty),
        Kind::Macro => patterns(db, program, file, it.name),
        Kind::Proc => decls.functions.get(it).map(|s| format!("macro {}", sig(s))),
        _ => None,
    }
}

/// The capabilities of the package's own code, and `io` when it performs `io` without one
/// (facts.own-capabilities), and whether it holds an `unsafe` block (c.unsafe-in-api).
fn own_code(db: &Database, program: Program, out: &mut Api) {
    for call in stilt_types::packages::io_calls(db, program, 0) {
        match call.need {
            Need::Unsafe => out.unsafe_code = true,
            need => {
                out.needs.insert(need.text().to_owned());
            }
        }
    }
}

/// A `pub` macro's shape: its patterns, which are part of its module's API, while its
/// templates are its body (macros.syntax-declarations).
fn patterns(db: &Database, program: Program, file: SourceFile, name: Name) -> Option<String> {
    stilt_hir::module_hir(db, program, file)
        .items
        .iter()
        .find_map(|i| match i {
            ItemHir::Decl(Decl {
                kind: DeclKind::Macro(m),
                ..
            }) if m.name == *name => Some(format!("syntax {}", m.patterns)),
            _ => None,
        })
}

fn item(kind: api::Kind, shape: String) -> Entry {
    Entry {
        kind,
        shape,
        facts: Vec::new(),
        stored: Vec::new(),
        default: false,
        declared: None,
        takes: None,
    }
}

fn place(address: String, of: &str) -> Place {
    Place {
        address,
        of: of.to_owned(),
    }
}

/// What a function `name` of the type `owner`, one that takes `self` or not, takes over when a
/// version adds it (versions.change-needed): a method, the calls of a field of its name, whose type
/// is a function type or one that can stand for one, and a function without `self`, the queries of
/// `std.meta` (meta.shape-and-name).
fn takes(owner: &TypeInfo, of: &Place, name: &str, kind: MemberKindInfo) -> Option<Takes> {
    let field = match &owner.def {
        TypeDefInfo::Record(fields) => fields.iter().find(|(n, _)| &**n == name),
        TypeDefInfo::Variants(_) | TypeDefInfo::Builtin => None,
    };
    let callable = |(_, t): &(Name, Ty)| matches!(t, Ty::Fn(_) | Ty::Param(_) | Ty::App(..));
    let what = match kind {
        MemberKindInfo::Method(_) if field.is_some_and(callable) => Taken::Field,
        MemberKindInfo::Function if matches!(name, "shape" | "name") => Taken::Reflection,
        _ => return None,
    };
    Some(Takes {
        of: of.clone(),
        what,
    })
}

/// A function's limitable facts, and the limits for which it has a stored call open.
type Facts = (Vec<String>, Vec<String>);

fn with(entry: Entry, (facts, stored): Facts) -> Entry {
    Entry {
        facts,
        stored,
        ..entry
    }
}

/// A type with its members, or a trait with its functions and constants.
fn types(
    out: &mut Api,
    decls: &Declarations,
    (home, it): (&str, &Item),
    kind: Kind,
    fact: &dyn Fn(&FnRef) -> Facts,
) {
    let address = format!("{home}.{}", it.name);
    let at = place(address.clone(), TYPE);
    if kind == Kind::Trait {
        let Some(info) = decls.traits.get(it) else {
            return;
        };
        let shape = format!("trait<{}; {}>", info.params.len(), info.arity);
        out.entries.insert(at, item(api::Kind::Item, shape));
        for m in &info.methods {
            let facts = fact(&FnRef::DefaultMethod(it.clone(), m.name));
            let shape = member(m.kind, &m.signature);
            let entry = Entry {
                default: m.has_default,
                ..with(item(api::Kind::TraitMember, shape), facts)
            };
            let at = place(format!("{address}.{}", m.name), TYPE);
            out.entries.insert(at, entry);
        }
        return;
    }
    if kind == Kind::Effect {
        let shape = decls.effects.get(it).map_or_else(String::new, effect_shape);
        out.entries.insert(at, item(api::Kind::Item, shape));
        return;
    }
    let Some(info) = decls.types.get(it) else {
        return;
    };
    out.entries
        .insert(at.clone(), item(api::Kind::Item, type_shape(info)));
    let members = decls.inherent.get(it).into_iter().flatten();
    for m in members.filter(|m| m.is_pub) {
        let facts = fact(&FnRef::Member(it.clone(), m.name));
        let entry = Entry {
            takes: takes(info, &at, &m.name, m.kind),
            ..with(item(api::Kind::Member, member(m.kind, &m.signature)), facts)
        };
        let at = place(format!("{address}.{}", m.name), TYPE);
        out.entries.insert(at, entry);
    }
}

/// A type's parameters, the types of the value parameters among them, and its fields or its
/// variants, in order.
fn type_shape(t: &TypeInfo) -> String {
    let values = list(t.values.iter().map(|(i, t)| format!("{i}: {}", ty(t))));
    let pack = if t.pack { ".." } else { "" };
    let params = format!("<{}{pack}; {values}>", t.params.len());
    match &t.def {
        TypeDefInfo::Record(fields) => format!(
            "{params} {{{}}}",
            list(fields.iter().map(|(n, t)| format!("{n}: {}", ty(t))))
        ),
        TypeDefInfo::Variants(vs) => format!(
            "{params} {}",
            list(
                vs.iter()
                    .map(|(n, ts)| format!("{n}({})", list(ts.iter().map(ty))))
            )
        ),
        TypeDefInfo::Builtin => "builtin".to_owned(),
    }
}

/// The trait impls of the package's modules that another package can see, those of a trait and a
/// type that are both `pub` (program.visibility), each with its methods' implicit effects.
fn impls(
    out: &mut Api,
    decls: &Declarations,
    (modules, name): (&HashSet<Name>, &str),
    fact: &dyn Fn(&FnRef) -> Facts,
) {
    let visible = |(tr, owner): &(Item, Item)| {
        decls.traits.get(tr).is_some_and(|t| t.is_pub)
            && decls.types.get(owner).is_some_and(|t| t.is_pub)
    };
    for (key @ (tr, owner), info) in &decls.trait_impls {
        if !modules.contains(&info.module) || !visible(key) {
            continue;
        }
        let home = if &*info.module == "main" {
            name.to_owned()
        } else {
            format!("{name}.{}", info.module)
        };
        let address = format!("{home}.{}.{}", owner.name, tr.name);
        let trait_args = list(info.trait_args.iter().map(ty));
        let shape = format!(
            "impl<{}> {}.{}<{trait_args}> for {}",
            bounds(&info.generics, &info.values, &info.bound_args),
            tr.home,
            tr.name,
            ty(&info.self_ty)
        );
        let of = format!("{}.{} for {}.{}", tr.home, tr.name, owner.home, owner.name);
        let of_trait = type_place((modules, name), tr);
        let of_type = type_place((modules, name), owner);
        // An impl has each member of its trait, the trait's default where it writes none.
        let members = || decls.traits.get(tr).into_iter().flat_map(|t| &t.methods);
        let taken = |member: &str, kind| {
            let info = decls.types.get(owner)?;
            takes(info, &of_type, member, kind)
        };
        let entry = Entry {
            takes: members().find_map(|m| taken(&m.name, m.kind)),
            ..item(api::Kind::Impl, shape)
        };
        out.entries.insert(place(address.clone(), &of), entry);
        for m in members() {
            let written = info.members.iter().any(|w| w.name == m.name);
            let f = if written {
                FnRef::ImplMethod(tr.clone(), owner.clone(), m.name)
            } else {
                FnRef::DefaultMethod(tr.clone(), m.name)
            };
            let entry = Entry {
                default: !written,
                declared: Some(place(format!("{}.{}", of_trait.address, m.name), TYPE)),
                takes: taken(&m.name, m.kind),
                ..with(item(api::Kind::Member, String::new()), fact(&f))
            };
            let at = place(format!("{address}.{}", m.name), &of);
            out.entries.insert(at, entry);
        }
    }
}

/// The place of a type or a trait: that of its entry when it is the package's, and otherwise one that
/// no entry has.
fn type_place((modules, name): (&HashSet<Name>, &str), it: &Item) -> Place {
    let home = match &*it.home {
        "main" if modules.contains(&it.home) => name.to_owned(),
        _ if modules.contains(&it.home) => format!("{name}.{}", it.home),
        _ => format!("/{}", it.home),
    };
    place(format!("{home}.{}", it.name), TYPE)
}

/// The limitable facts of each function of the package's files (versions.limitable-facts).
pub(crate) fn facts(
    db: &Database,
    program: Program,
    files: &[SourceFile],
) -> HashMap<FnRef, Vec<String>> {
    (bodies(db, program, files).into_iter())
        .map(|(f, file, index)| (f, limitable(db, program, file, index)))
        .collect()
}

/// The limitable facts of a function's body, as `without` names them, in the order that `stilt show`
/// prints them: those that `stilt-types` infers as they are when verification proves nothing
/// (versions.limitable-facts; versions.facts-without-proofs), and the `copy` and `alloc` of the
/// writes to shared data (facts.copy).
fn limitable(db: &Database, program: Program, file: SourceFile, index: u32) -> Vec<String> {
    let mut has = stilt_types::facts::api_effects(db, program, file, index);
    let copies = stilt_rc::copy_causes(db, program, file, index);
    has.extend(copies.into_iter().map(|c| c.0));
    let shown = SHOWN.iter().filter(|e| has.contains(e));
    shown.map(|e| e.word().to_owned()).collect()
}

/// The limits for which a function's body has a stored call open, as `without` names them, in the
/// order that `stilt show` prints facts (facts.stored-calls; versions.limitable-facts).
fn open_stored(db: &Database, program: Program, file: SourceFile, index: u32) -> Vec<String> {
    let calls = stilt_types::facts::api_stored(db, program, file, index);
    let open = SHOWN
        .iter()
        .filter(|e| calls.iter().any(|&l| !e.limited(l)));
    open.map(|e| e.word().to_owned()).collect()
}

/// The functions of the package's files, each with its body's file and index.
fn bodies(db: &Database, program: Program, files: &[SourceFile]) -> Vec<(FnRef, SourceFile, u32)> {
    // Only the standard library has natives, which only its documentation reads (docs.std).
    let std = program.std(db);
    let natives = if files.iter().any(|f| std.contains(f)) {
        stilt_mir::native_bodies(db, program)
    } else {
        HashMap::new()
    };
    let mut found = Vec::new();
    for (f, code) in &stilt_mir::bodies(db, program).code {
        let (file, index) = match code {
            Code::Body(file, index) => (file, index),
            Code::Native => match natives.get(f) {
                Some((file, index)) => (file, index),
                None => continue,
            },
        };
        if files.contains(file) {
            found.push((f.clone(), *file, *index));
        }
    }
    found
}
