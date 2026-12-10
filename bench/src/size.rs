//! The code-size part of the report: the bytes of machine code that
//! each program's release build holds beyond the empty program's, over the same for its baseline.
//! Both languages instantiate generic code, so the measure shows what a release build's choice of
//! instantiations (builds.specialization) costs in code against Rust's, apart from the runtime and
//! the standard library that every program of each language holds.

use std::path::Path;

use object::{Object, ObjectSection, SectionKind};

use crate::budgets::Budgets;
use crate::report::{Row, geomean};

/// The bytes of machine code in the executable `exe`: the sizes of its sections of code. They leave
/// out its symbols, its debug information and its data, so that neither side's choice to strip
/// them moves the measure.
pub(crate) fn code_bytes(exe: &Path) -> Result<u64, String> {
    let data = std::fs::read(exe).map_err(|e| format!("cannot read {}: {e}", exe.display()))?;
    let file =
        object::File::parse(&*data).map_err(|e| format!("cannot read {}: {e}", exe.display()))?;
    Ok(file
        .sections()
        .filter(|s| s.kind() == SectionKind::Text)
        .map(|s| s.size())
        .sum())
}

/// The bytes of machine code in the empty program's release build and in the empty Rust
/// program, which every program of each language holds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Empty {
    pub(crate) stilt: u64,
    pub(crate) rust: u64,
}

impl Row {
    /// The bytes of code of the release build beyond the empty program's, and of the baseline
    /// beyond the empty Rust program's.
    fn own_code(&self, empty: Empty) -> (u64, u64) {
        (
            self.release_code.saturating_sub(empty.stilt),
            self.rust_code.saturating_sub(empty.rust),
        )
    }

    /// The release build's own code over the baseline's. A program's own code is never empty, so
    /// the least of each is a byte, which keeps the ratio finite.
    fn code_ratio(&self, empty: Empty) -> f64 {
        let (stilt, rust) = self.own_code(empty);
        // Sizes of code are far below 2^52 bytes, so they convert exactly.
        #[expect(clippy::cast_precision_loss)]
        let (stilt, rust) = (stilt.max(1) as f64, rust.max(1) as f64);
        stilt / rust
    }
}

/// Prints each program's own code in its release build and in its baseline, and their ratio.
pub(crate) fn table(rows: &[Row], empty: Empty) {
    let kib = |n: u64| n.div_ceil(1024);
    println!(
        "{:<16}{:>12}{:>12}{:>8}",
        "code", "stilt KiB", "rust KiB", "ratio"
    );
    for r in rows {
        let (stilt, rust) = r.own_code(empty);
        println!(
            "{:<16}{:>12}{:>12}{:>8.2}",
            r.name,
            kib(stilt),
            kib(rust),
            r.code_ratio(empty)
        );
    }
}

/// The verdict of code-size: the geometric mean of the ratios, within its budget.
pub(crate) fn verdict(budgets: &Budgets, rows: &[Row], empty: Empty) -> Result<bool, String> {
    let mean = geomean(rows.iter().map(|r| r.code_ratio(empty)));
    let budget = budgets.get("code-size", "geomean")?;
    let met = mean <= budget;
    println!(
        "{} code-size: the release builds' code beyond the empty program's is {mean:.2} times the baselines', as a geometric mean, at most {budget}",
        if met { "MET    " } else { "NOT MET" }
    );
    Ok(met)
}
