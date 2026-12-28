//! The function that frees data objects, `lt_release`, which `program.c` defines for the
//! layouts of the objects that the program makes ([`layouts`]), so that freeing a value of a
//! recursive type reads each object's fields where its layout says they are, rather than find
//! them in the layout's bits one by one, as the runtime's generic code does. It isn't one
//! function per type: an object's layout tells its fields whatever its type, so one function
//! frees values of types that hold one another, and closures, with no more tests.
//!
//! It takes no stack in proportion to a value's depth. An object whose last reference goes
//! waits in a list, whose links are the first words of the objects in it, until its own fields
//! are released. What isn't a data object of the program's that its thread alone reaches, such
//! as a list, a string, a task's handle and an object that threads share, goes to the runtime,
//! which frees what only it holds without calling back, and so does everything on a thread that
//! doesn't own the pool that the C reaches. The pool's counts of bytes and objects change once
//! for all the objects freed. The loop is a function apart, so that what goes to the runtime
//! saves none of the registers that the loop needs.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::Arc;

use stilt_mir::mir::{Function, Heapness, INLINE_FIELDS, Rvalue, Stmt, data_layout};
use stilt_runtime::layout::HEADER;

/// The most layouts that the function has a case for, and the most fields those cases release,
/// which bound its size. The objects of every other layout find their fields in its bits.
const MOST_LAYOUTS: usize = 16;
const MOST_FIELDS: u32 = 64;

/// What the function is made of, which only the file that defines it holds.
const HELPERS: &str = include_str!("releases.h");

/// The line that tells the header that the program defines `lt_release`.
pub(crate) const DEFINED: &str = "#define LT_RELEASES 1\n";

/// The layout words of the small data objects that the functions make, when the heapness of each
/// field is known, but for those past the bounds: those that the most places make first.
pub(crate) fn layouts(functions: &[Arc<Function>]) -> Vec<u32> {
    let mut places: BTreeMap<u32, usize> = BTreeMap::new();
    for s in functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.stmts)
    {
        if let Stmt::Assign(_, Rvalue::Alloc(_, fields) | Rvalue::AllocIn(_, _, fields, _)) = s
            && let Some(layout) = layout(fields.iter().map(|(_, h)| *h))
        {
            *places.entry(layout).or_default() += 1;
        }
    }
    let mut by_places: Vec<(u32, usize)> = places.into_iter().collect();
    by_places.sort_by_key(|&(layout, n)| (std::cmp::Reverse(n), layout));
    let mut left = MOST_FIELDS;
    let mut out: Vec<u32> = by_places
        .into_iter()
        .map(|(layout, _)| layout)
        .filter(|&layout| {
            let fields = heap_fields(layout).count_ones();
            let fits = fields <= left;
            left -= if fits { fields } else { 0 };
            fits
        })
        .take(MOST_LAYOUTS)
        .collect();
    out.sort_unstable();
    out
}

/// The layout word of a small object of fields of these heapnesses, if each is known.
fn layout(fields: impl Iterator<Item = Heapness>) -> Option<u32> {
    let mut mask = 0u64;
    let mut len = 0;
    for h in fields {
        let Heapness::Static(heap) = h else {
            return None;
        };
        if len == INLINE_FIELDS {
            return None;
        }
        mask |= u64::from(heap) << len;
        len += 1;
    }
    Some(data_layout(len, mask))
}

/// The bits of a small object's layout word that name its heap fields.
fn heap_fields(layout: u32) -> u32 {
    layout ^ 1 << layout.ilog2()
}

/// Writes `lt_release`, with a case for each of `layouts`.
pub(crate) fn define(layouts: &[u32], out: &mut String) {
    out.push_str(HELPERS);
    out.push_str(
        "static __attribute__((noinline)) void lt_release_data(u64 o) {\n\
         lt_dead d = {0, 0, 0};\n\
         for (;;) {\n\
         switch (*(u32 *)(o + LT_LAYOUT)) {\n",
    );
    for &layout in layouts {
        let _ = write!(out, "case {layout:#x}U:");
        let heap = heap_fields(layout);
        for i in (0..layout.ilog2()).filter(|i| heap >> i & 1 == 1) {
            let _ = write!(out, " lt_let_go(&d, lt_load(o + {}));", field(i));
        }
        let _ = writeln!(out, " lt_bury(&d, o, {}); break;", field(layout.ilog2()));
    }
    out.push_str(
        "default: lt_release_by_layout(&d, o);\n\
         }\n\
         if (d.next == 0) break;\n\
         o = d.next; d.next = lt_load(o);\n\
         }\n\
         stilt_rt_pool.bytes -= d.bytes; stilt_rt_pool.objects -= d.objects;\n\
         }\n\
         void lt_release(u64 o) {\n\
         if (lt_is_own_data(o) && lt_owns_pool()) lt_release_data(o); else stilt_rt_drop(o);\n\
         }\n",
    );
}

/// The offset of field `i` of a data object, which is the size of an object of `i` fields.
fn field(i: u32) -> u32 {
    HEADER.unsigned_abs() + 8 * i
}

#[cfg(test)]
mod tests {
    use super::{Heapness, define, layout, layouts};

    #[test]
    fn a_layout_is_known_when_each_field_is() {
        let heap = |bits: &[bool]| layout(bits.iter().map(|&b| Heapness::Static(b)));
        assert_eq!(heap(&[true, true]), Some(0b111));
        assert_eq!(heap(&[false, true, false]), Some(0b1010));
        assert_eq!(
            heap(&[true; 31]),
            None,
            "a large object's isn't in its word"
        );
        let witness = Heapness::Witness(stilt_mir::mir::Local(0));
        assert_eq!(layout([Heapness::Static(true), witness].into_iter()), None);
        assert_eq!(layouts(&[]), [0u32; 0]);
    }

    #[test]
    fn a_case_releases_the_heap_fields_and_gives_back_the_size() {
        let mut out = String::new();
        define(&[0b1010], &mut out);
        assert!(out.contains("case 0xaU: lt_let_go(&d, lt_load(o + 24)); lt_bury(&d, o, 40);"));
    }
}
