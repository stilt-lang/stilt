//! The stored calls of each function, each at the operation of its body that makes or inherits
//! it, with the limits of the called value's type, which `stilt show` prints (facts.stored-calls
//! and facts.visibility).

use stilt_db::{Db, Program, SourceFile};
use stilt_hir::body_starts;
use stilt_hir::decls::QueriedOnce;
use stilt_hir::hir::Limits;
use stilt_syntax::TextRange;

use crate::analyses::implicit;
use crate::queries::{body_owner, implicit_effects, module_info, scope};

/// An operation of a function's body that makes a stored call, or names a function that has one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredCause {
    /// Where the operation is in its file.
    pub at: TextRange,
    /// The limits of the called value's type.
    pub limits: Limits,
    /// What the operation does, as "a call through the field `on_sample`" or "`inner` makes a
    /// call through the field `plain`".
    pub says: String,
}

/// The operations of the body `index` of a file's module that give its function a stored call,
/// in the order of the body, once for each set of limits each gives (facts.stored-calls). A body
/// that isn't a function's has none, and so has one with an error (facts.bodies-with-errors).
#[must_use]
pub fn stored_causes(
    db: &dyn Db,
    program: Program,
    file: SourceFile,
    index: u32,
) -> Vec<StoredCause> {
    let module = module_info(db, program, file);
    let Some(key) = body_owner(db, program, file, index).key(module.name) else {
        return Vec::new();
    };
    let decls = QueriedOnce::new(db, program);
    let scope = scope(db, program, file, index, Some(&key));
    let Some(sites) = implicit::code_sites(&decls, &scope) else {
        return Vec::new();
    };
    let start = body_starts(db, program, file)[index as usize];
    implicit::stored_causes(module.name, implicit_effects(db, program), &sites)
        .into_iter()
        .map(|(at, limits, says)| StoredCause {
            at: at + start,
            limits,
            says,
        })
        .collect()
}
