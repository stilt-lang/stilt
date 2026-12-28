//! The names that a module's templates and quotes write after a `.`, each where it stands in its
//! file, where `stilt migrate` rewrites it (editions.migrate).

use stilt_db::{Db, SourceFile};
use stilt_syntax::ast::{self, AstNode};
use stilt_syntax::{SyntaxKind, SyntaxNode, TextRange};

use super::quotes::member_names;
use crate::hir::{Name, Source, Writer};
use crate::macros::{MacroArm, TItem, macro_defs};

/// A name that a template or a quote writes after a `.`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrittenName {
    /// Which it is, as a name in an expansion holds it.
    pub source: Source,
    /// The name.
    pub name: Name,
    /// Where it stands in its file.
    pub at: TextRange,
    /// The macro whose template or whose body holds it, or none for a quote of a function.
    pub within: Option<Name>,
}

/// The names that the templates and the quotes of the module `module`, in `file`, write after a
/// `.`.
#[must_use]
pub fn written_names(db: &dyn Db, module: Name, file: SourceFile) -> Vec<WrittenName> {
    let mut found = Vec::new();
    for (def, _) in &macro_defs(db, file).defs {
        for (arm, i) in def.arms.iter().zip(0..) {
            let mut names = Vec::new();
            template_names(&arm.template, &mut false, &mut names);
            found.extend(names.into_iter().map(|(name, at)| WrittenName {
                source: Source {
                    module,
                    by: Writer::Template(def.name, i),
                    token: offset(arm, at),
                },
                name,
                at,
                within: Some(def.name),
            }));
        }
    }
    let tree = stilt_db::parse(db, file).tree();
    for q in (tree.syntax().descendants()).filter_map(ast::QuoteExpr::cast) {
        let within = macro_of(q.syntax());
        let names = member_names(module, &q).into_iter();
        found.extend(names.map(|(source, name, at)| WrittenName {
            source,
            name,
            at,
            within,
        }));
    }
    found
}

/// Where a token at `at` stands in the text of an arm's template.
fn offset(arm: &MacroArm, at: TextRange) -> u32 {
    u32::from(at.start() - arm.at.start())
}

/// The names after a `.` among a template's items, `dot` being whether one came last.
fn template_names(items: &[TItem], dot: &mut bool, out: &mut Vec<(Name, TextRange)>) {
    for item in items {
        match item {
            TItem::Token(SyntaxKind::DOT, ..) => {
                *dot = true;
                continue;
            }
            TItem::Token(_, name, at) if *dot => out.push((*name, *at)),
            TItem::Token(..) | TItem::Frag(..) => {}
            TItem::Rep(rep) => template_names(&rep.items, &mut false, out),
            TItem::Group(_, inner, ..) => template_names(inner, &mut false, out),
        }
        *dot = false;
    }
}

/// The procedural macro whose body holds a node, if one does.
fn macro_of(node: &SyntaxNode) -> Option<Name> {
    let f = node.ancestors().find_map(ast::Fn::cast)?;
    let name = f.name().filter(|_| f.is_macro())?;
    Some(Name::from(name.text()))
}
