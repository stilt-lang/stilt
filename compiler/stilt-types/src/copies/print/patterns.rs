//! The print of patterns: each constructor, literal and field, and each local that a pattern binds,
//! with its type.

use stilt_hir::hir::ListRest;

use super::Printer;
use crate::tast::{Pat, PatKind};

impl Printer<'_> {
    fn pats(&mut self, pats: &[Pat]) {
        self.tag("(");
        for p in pats {
            self.pat(p);
        }
        self.tag(")");
    }

    pub(super) fn pat(&mut self, p: &Pat) {
        match &p.kind {
            PatKind::Wild => self.tag("_"),
            PatKind::Bind(id) => {
                self.local(*id);
                self.ty(&p.ty);
            }
            PatKind::Int(text) => {
                self.text(&text.replace('_', ""));
                self.ty(&p.ty);
            }
            PatKind::Str(text) => self.text(text),
            PatKind::Bool(b) => self.tag(if *b { "true" } else { "false" }),
            PatKind::Tuple(items) => {
                self.tag("tuple");
                self.pats(items);
            }
            PatKind::Const(e) => {
                self.tag("const");
                self.expr(e);
            }
            PatKind::Variant(item, payload) => {
                self.tag("variant");
                self.item(item);
                self.pats(payload);
            }
            PatKind::Record(fields) => {
                self.tag("record");
                for (name, field) in fields {
                    self.text(name);
                    self.pat(field);
                }
                self.tag("end");
            }
            PatKind::List(items, rest) => {
                self.tag("list");
                self.pats(items);
                match rest {
                    ListRest::Exact => self.tag("exact"),
                    ListRest::Rest => self.tag(".."),
                    ListRest::Bind(id) => {
                        self.tag("..");
                        self.local(*id);
                    }
                }
            }
            PatKind::Or(alternatives) => {
                self.tag("or");
                self.pats(alternatives);
            }
            PatKind::Error => self.tag("!"),
        }
    }
}
