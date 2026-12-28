//! Members of types and traits named as `Type.m` or `Trait.m`.

use stilt_diag::{Diagnostic, Edit, Fix, MAX_FIXES, codes};
use stilt_hir::decls::{MemberInfo, MemberKindInfo, TraitMethod, TypeDefInfo};
use stilt_hir::hir::{self, Arg, Ident, Item, MemberOwner, Mode, TypeRef};
use stilt_syntax::{TextRange, TextSize};

use super::lookup::Found;
use super::types::{Instance, Sig};
use super::{Cx, State, error_node, node};
use crate::tast::{self, Callee, ExprKind};
use crate::ty::{Subst, Ty};

/// How a call names a trait's method without its trait, which a fix or `stilt migrate` rewrites to
/// name it (traits.qualified-calls).
pub(super) enum Unqualified<'h> {
    /// The call `r.m(…)`, at `at`.
    Method {
        at: TextRange,
        receiver: &'h hir::Expr,
        args: &'h [Arg],
    },
    /// `Type.m`, whose type is at the span.
    Member(TextRange),
}

impl Unqualified<'_> {
    /// The edits that write the call as `Trait.m(x, …)`, of the method `m` of the trait that the
    /// module writes `tr`, with an `inout` receiver marked. For a call whose receiver is the
    /// parameter of the closure that the key path at `root` means, the edits leave the parameter
    /// out, which stands nowhere. None where a macro writes the parts of the call in another
    /// order than the call's.
    pub(super) fn qualified(
        &self,
        tr: &str,
        m: &TraitMethod,
        root: Option<TextRange>,
    ) -> Option<Vec<Edit>> {
        let span = |from, to| (from <= to).then(|| TextRange::new(from, to));
        Some(match self {
            Self::Method { at, receiver, args } => {
                let receiver = root.map_or(receiver.at, |r| TextRange::empty(r.start()));
                let mark = match m.kind {
                    MemberKindInfo::Method(Mode::Inout) => "inout ",
                    _ => "",
                };
                let rest = args.first().map_or(at.end(), |a| a.at.start());
                let close = if args.is_empty() { ")" } else { ", " };
                let before = span(at.start(), receiver.start())?;
                vec![
                    Edit::replace(before, format!("{tr}.{}({mark}", m.name)),
                    Edit::replace(span(receiver.end(), rest)?, close),
                ]
            }
            Self::Member(ty) => vec![Edit::replace(*ty, tr)],
        })
    }
}

impl State<'_> {
    /// Whether the code that writes `name` sees the member `m` it names, or E0213
    /// (program.visibility).
    pub(super) fn require_visible(&mut self, name: &Ident, m: &MemberInfo) -> bool {
        let seen = self.sees_member(m, name.at);
        if !seen {
            let message = format!("`{}` is private to module `{}`", name.name, m.owner.home);
            self.error(codes::E0213, name.at, message);
        }
        seen
    }

    /// traits.ambiguous-methods, with a fix for each of the first two traits, which names it.
    pub(super) fn ambiguous(&mut self, name: &Ident, traits: &[Item], call: &Unqualified<'_>) {
        let listed: Vec<String> = traits.iter().map(|t| format!("`{}`", t.name)).collect();
        let message = format!("`{}` is a method of {}", name.name, listed.join(" and "));
        let in_key_path = self.key_path_of(call).is_some();
        // One that is private to another module can't be named (program.visibility).
        let fixes = traits
            .iter()
            .filter(|t| !in_key_path && self.sees_trait(t, name.at))
            .take(MAX_FIXES)
            .filter_map(|t| {
                let tr = self.spelled(t)?;
                let m = self.trait_methods(t, &name.name).first().copied()?;
                let edits = call.qualified(&tr, m, None)?;
                Some(Fix::new(format!("call `{tr}`'s `{}`", m.name), edits))
            })
            .collect();
        self.error_fixed(codes::E0319, name.at, message, fixes);
    }

    /// A method of a trait, named as `Trait.m`. A function without `self` or a constant named that
    /// way is E0330: nothing names the type whose impl is meant (traits.functions-without-self).
    fn trait_member(
        &mut self,
        at: TextRange,
        trait_item: &Item,
        name: &Ident,
        expected: Option<&Ty>,
    ) -> Option<(Callee, Instance)> {
        let Some(m) = self.trait_methods(trait_item, &name.name).first().copied() else {
            if !self.unknown_in(trait_item, &name.name) {
                let message = format!("`{}` has no method `{}`", trait_item.name, name.name);
                let methods = self.trait_method_names(trait_item);
                self.not_found(codes::E0314, name, message, methods.iter().map(|n| &**n));
            }
            return None;
        };
        if !m.is_method() {
            self.named_without_type(at, trait_item, (name, m), expected);
            return None;
        }
        let receiver = self.fresh(at);
        let self_ty = self.self_for(trait_item, &receiver, at);
        self.obligation(
            self.implementer(trait_item, &receiver, &self_ty),
            trait_item.clone(),
            name.at,
        );
        let fixed = self.trait_params(trait_item, &receiver, at);
        let sig = Sig::of(&m.signature, None).with_fixed(fixed);
        let inst = self.instantiate(name.at, &sig, Some(&self_ty), at);
        Some((
            Callee::TraitMethod(trait_item.clone(), m.name, receiver),
            inst,
        ))
    }

    /// E0330: `Trait.f` for a function without `self`, or `Trait.NAME`, at the path that names
    /// the trait, whose fix writes the type the use expects there instead.
    fn named_without_type(
        &mut self,
        at: TextRange,
        trait_item: &Item,
        (name, m): (&Ident, &TraitMethod),
        expected: Option<&Ty>,
    ) {
        let dot = name
            .at
            .start()
            .checked_sub(TextSize::from(1))
            .unwrap_or(at.start());
        let path = TextRange::new(at.start(), dot.max(at.start()));
        let what = if m.kind == MemberKindInfo::Constant {
            "constant"
        } else {
            "function without `self`"
        };
        let ty = expected
            .map(|t| self.table.shape(t))
            .filter(|t| self.traits().has_impl(t, trait_item) || !self.bounded(t).is_empty())
            .and_then(|t| self.written(&t).map(|w| (w, t)));
        let example = ty.as_ref().map_or("T", |(w, _)| w.as_str());
        let message = format!(
            "`{}` is a {what} of `{}`, so it is named on a type, as `{example}.{}`",
            m.name, trait_item.name, m.name
        );
        let fixes = ty
            .map(|(w, _)| Fix::new(format!("name `{w}`"), vec![Edit::replace(path, w)]))
            .into_iter()
            .collect();
        self.error_fixed(codes::E0330, path, message, fixes);
    }

    /// A member of a type, named as `Type.m`.
    fn type_member(
        &mut self,
        at: TextRange,
        t: &TypeRef,
        name: &Ident,
    ) -> Option<(Callee, Instance)> {
        let ty = self.named_type(t);
        let resolved = self.resolved(&ty);
        if resolved == Ty::Error {
            return None;
        }
        match self.find_named(&resolved, name) {
            Found::Inherent(m) => {
                self.dated_method(name, m);
                self.require_visible(name, m);
                let inst = self.instantiate(name.at, &Sig::of(&m.signature, None), None, at);
                let impl_params: Vec<_> = m.impl_generics.iter().map(|(v, _)| v.clone()).collect();
                let impl_args: Vec<Ty> =
                    inst.targs.iter().take(impl_params.len()).cloned().collect();
                let impl_self = self.table.subst(
                    &Subst {
                        types: impl_params.into_iter().zip(impl_args).collect(),
                        ..Subst::default()
                    },
                    &Ty::from_hir(&m.self_ty, None),
                );
                self.expect(t.at, &impl_self, &resolved);
                Some((Callee::Member(m.owner.clone(), m.name), inst))
            }
            Found::ViaTrait(trait_item, m) => {
                let call = Unqualified::Member(t.at);
                self.dated_trait(name, &resolved, (&trait_item, m), &call);
                if m.kind == MemberKindInfo::Constant {
                    self.leave_undecided(&resolved);
                }
                self.obligation(&resolved, trait_item.clone(), name.at);
                let self_ty = self.self_for(&trait_item, &resolved, at);
                let fixed = self.trait_params(&trait_item, &resolved, at);
                let sig = Sig::of(&m.signature, None).with_fixed(fixed);
                let inst = self.instantiate(name.at, &sig, Some(&self_ty), at);
                Some((Callee::TraitMethod(trait_item, m.name, resolved), inst))
            }
            Found::Ambiguous(traits) => {
                self.ambiguous(name, &traits, &Unqualified::Member(t.at));
                None
            }
            Found::Missing => {
                if self.variant_through_type(&resolved, name, t.at) {
                    return None;
                }
                if self.left_out(&resolved, &name.name) {
                    self.leave_undecided(&resolved);
                } else if !self.old_name(&resolved, name) {
                    let message =
                        format!("`{}` has no member `{}`", self.show(&resolved), name.name);
                    let members = self.method_names(&resolved, name.at, false);
                    self.not_found(codes::E0314, name, message, members.iter().map(|n| &**n));
                }
                None
            }
        }
    }

    /// A member of a type or a trait, named as `Type.m` or `Trait.m` (traits.qualified-calls and
    /// traits.associated-functions), as a callee with its instantiated signature. `expected` is the
    /// type the use expects, if it is known, which a fix of E0330 writes.
    pub(super) fn member(
        &mut self,
        at: TextRange,
        owner: &MemberOwner,
        name: &Ident,
        expected: Option<&Ty>,
    ) -> Option<(Callee, Instance)> {
        match owner {
            MemberOwner::Trait(t) => self.trait_member(at, t, name, expected),
            MemberOwner::Type(t) => self.type_member(at, t, name),
        }
    }

    /// A trait's constant has one value for each impl (traits.trait-constants), and a member that
    /// an error leaves out has the error type (errors.error-type). So naming one on a type written
    /// without its arguments, as `List.MAX`, leaves them undecided, which is no error.
    fn leave_undecided(&mut self, ty: &Ty) {
        let Ty::Con(_, args) = ty else { return };
        let open = args.iter().filter_map(|a| self.table.unsolved(a));
        self.unknown.extend(open.map(|v| v.id));
    }

    /// Whether a callee is a trait's constant, which a use reads rather than calls
    /// (traits.trait-constants).
    pub(super) fn is_trait_constant(&self, callee: &Callee) -> bool {
        let Callee::TraitMethod(t, n, _) = callee else {
            return false;
        };
        self.trait_methods(t, n)
            .first()
            .is_some_and(|m| m.kind == MemberKindInfo::Constant)
    }

    /// projections.call-is-place: a projection's call is a place, so its name is only called, and
    /// E0426 anywhere else.
    pub(super) fn projection_value(&mut self, at: TextRange) -> tast::Expr {
        let message = "a projection can only be called: its call is a place, so it has no \
                       function type";
        self.error(codes::E0426, at, message.to_owned());
        error_node(at)
    }

    pub(super) fn member_value(
        &mut self,
        cx: &mut Cx,
        (at, expected): (TextRange, Option<&Ty>),
        owner: &MemberOwner,
        name: &Ident,
    ) -> tast::Expr {
        if let Some(value) = self.reflect_value(at, owner, name) {
            return value;
        }
        let Some((target, inst)) = self.member(at, owner, name, expected) else {
            return error_node(at);
        };
        if inst.projection {
            return self.projection_value(at);
        }
        // traits.trait-constants: a trait's constant is read through the impl of the type it is
        // named on, as a call of it with no arguments.
        if self.is_trait_constant(&target) {
            self.perform_call(cx, inst.row.clone(), at);
            let kind = ExprKind::Call(target, inst.targs, Vec::new(), inst.row);
            return node(kind, inst.ret, at);
        }
        if let (Callee::Member(item, n), MemberOwner::Type(_)) = (&target, owner) {
            let is_constant = self
                .env
                .decls
                .inherent_members(item)
                .iter()
                .find(|m| m.name == *n)
                .is_some_and(|m| m.kind == MemberKindInfo::Constant);
            if is_constant {
                // declarations.impl-constants: the constant is the same for every type argument, so
                // `Type.NAME` leaves them undecided.
                for t in &inst.targs {
                    if let Some(v) = self.table.unsolved(t) {
                        self.unknown.push(v.id);
                    }
                }
                let kind = ExprKind::MemberConstant(item.clone(), *n, inst.targs);
                return node(kind, inst.ret, at);
            }
        }
        // A method named as a value has the limits of the type it is unified with
        // (facts.limited-function-values).
        let limits = self.table.fresh_limits();
        let ty = Ty::limited_func(inst.params, inst.ret, inst.row, limits);
        self.c_use(&target, &inst.targs, at);
        node(ExprKind::Callee(target, inst.targs), ty, at)
    }
}

impl State<'_> {
    /// `Shape.Circle`, a variant named through its type, as other languages write it: E0314 says
    /// that a variant is named alone (declarations.variant-types), and the fix deletes the type.
    fn variant_through_type(&mut self, ty: &Ty, name: &Ident, type_at: TextRange) -> bool {
        let Ty::Con(item, _) = ty else { return false };
        let Some(TypeDefInfo::Variants(variants)) = self.env.decls.type_info(item).map(|t| &t.def)
        else {
            return false;
        };
        if !variants.iter().any(|(n, _)| *n == name.name) {
            return false;
        }
        let message = format!(
            "`{}` is a variant, named alone rather than through `{}`",
            name.name,
            self.show(ty)
        );
        let written = TextRange::new(type_at.start(), name.at.start());
        let fix = Fix::new("name the variant alone", vec![Edit::delete(written)]);
        let d = Diagnostic::new(codes::E0314, name.at, message)
            .with_help("A variant's name is visible wherever its type is, in patterns and in expressions alike.")
            .with_fix(fix);
        self.errors.push(d);
        true
    }
}
