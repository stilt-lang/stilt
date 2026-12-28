//! Unsafe code and what C holds, while a body is checked (c.unsafe-operations, c.element-types and
//! c.lending-buffer): E0436 at an unsafe operation outside every `unsafe` block of the body, and
//! E0353 at a call that reads, writes, lends or makes values of a type C doesn't hold, decided once
//! the body's types are known.

use stilt_diag::{Diagnostic, codes};
use stilt_hir::foreign::{WIDEST_ADDRESS, is_c, layout, unheld};
use stilt_hir::hir;
use stilt_syntax::TextRange;

use super::State;
use crate::tast::Callee;
use crate::ty::Ty;

/// The calls whose first type argument C must hold (c.element-types, c.lending-buffer and
/// c.module-std-c): reading, writing and moving through an address, lending a list, and making a
/// value of zeros.
fn reads_c_memory(callee: &Callee) -> bool {
    match callee {
        Callee::Function(item) => is_c(item, "zero"),
        Callee::Member(owner, name) if is_c(owner, "Ptr") => {
            matches!(&**name, "read" | "write" | "read_list" | "offset")
        }
        Callee::Member(owner, name) => {
            crate::ty::is_prelude(owner, "List") && matches!(&**name, "with_ptr" | "with_mut_ptr")
        }
        _ => false,
    }
}

impl State<'_> {
    /// Whether a use of `callee` is unsafe (c.unsafe-operations): a foreign function, the reads and
    /// writes of a `c.Ptr`, and `to_str` on a `c.Str`.
    fn is_unsafe(&self, callee: &Callee) -> bool {
        match callee {
            Callee::Function(item) => self.env.decls.function(item).is_some_and(|s| s.foreign),
            Callee::Member(owner, name) if is_c(owner, "Ptr") => {
                matches!(&**name, "read" | "write" | "read_list")
            }
            Callee::Member(owner, name) => is_c(owner, "Str") && &**name == "to_str",
            Callee::TraitMethod(..) | Callee::Operation(..) => false,
        }
    }

    /// A call of `callee`, or a use of it as a value, at `at`, with its type arguments: E0436
    /// when it is unsafe and no `unsafe` block of the body holds it, and the type that C must
    /// hold, which [`State::c_elements`] checks once the body's types are known.
    pub(super) fn c_use(&mut self, callee: &Callee, targs: &[Ty], at: TextRange) {
        if self.is_unsafe(callee) && !self.unsafe_blocks.iter().any(|b| b.contains_range(at)) {
            let message = "this is an unsafe operation, which only an `unsafe because \"…\" { … }` \
                           block may hold";
            self.error(codes::E0436, at, message.to_owned());
        }
        if let Some(t) = targs.first().filter(|_| reads_c_memory(callee)) {
            self.c_elements.push((t.clone(), at));
        }
    }

    /// c.element-types, c.lending-buffer and c.module-std-c: E0353 at each call whose type C must
    /// hold and doesn't. A type that is still unknown, or has an error, has its own.
    pub(super) fn c_elements(&mut self) {
        for (t, at) in std::mem::take(&mut self.c_elements) {
            let Some(declared) = self.table.to_hir(&t) else {
                continue;
            };
            let decls = self.env.decls;
            if layout(decls, &declared, WIDEST_ADDRESS).is_some() {
                continue;
            }
            let (message, help) = match declared {
                // A type parameter's name is the body's to give.
                hir::Ty::Param(_) | hir::Ty::SelfTy => (
                    format!("C can't hold a `{}`, which may be any type", self.show(&t)),
                    "Write the function for one type that C holds, or take what reads the address \
                     as a function value.",
                ),
                _ => unheld(decls, &declared),
            };
            self.errors
                .push(Diagnostic::new(codes::E0353, at, message).with_help(help));
        }
    }
}
