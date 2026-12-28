//! What the registry answers about foreign functions: those that an object imports, and those that
//! its target's C library lacks (c.linked-functions).

use cranelift_codegen::ir::Signature;
use cranelift_module::{FuncId, Linkage, Module};

use super::Registry;
use super::asked::{Answer, Asked};

impl Registry {
    /// A foreign function that an object imports by its name, from the target's C library
    /// (c.build-targets), with C's signature `sig`.
    pub(crate) fn foreign(
        &mut self,
        module: &mut dyn Module,
        name: &str,
        sig: &Signature,
    ) -> Result<FuncId, String> {
        let id = if let Some(&id) = self.imports.get(name) {
            id
        } else {
            let id = module
                .declare_function(name, Linkage::Import, sig)
                .map_err(|e| format!("cannot import {name}: {e}"))?;
            self.imports.insert(name.to_owned(), id);
            id
        };
        self.ask(
            || Asked::Foreign(name.to_owned(), sig.clone()),
            Answer::Function(id),
        );
        Ok(id)
    }

    /// Whether the target's C library lacks the function `name`, recorded among what the
    /// compilation asked, so that another toolchain compiles the call again.
    pub(crate) fn lacks(&mut self, name: &str) -> bool {
        let lacks = self.missing.contains(name);
        self.ask(|| Asked::Lacks(name.to_owned(), lacks), Answer::None);
        lacks
    }
}
