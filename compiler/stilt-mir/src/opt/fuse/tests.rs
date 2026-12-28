//! What fusion takes a pointer to reach: every word of the value in memory that it points into, so
//! that a loop which writes one word through it isn't taken to leave the others as they were.

use super::sites::Sites;
use super::stage::Stage;
use crate::mir::{Function, Local, Operand, Repr, Rvalue, Stmt};
use crate::opt::tests::{assign, decl, function, op, ret};

/// `_3 = &_1`, `_4 = _3 + 1 word`, `*_4 = _0`, where `_1` and `_2` are the words of one value, and
/// `_0` the location: the store writes `_2`.
fn a_store_into_the_second_word() -> Function {
    let mut f = function(
        &[],
        4,
        &[],
        vec![ret(vec![
            assign(3, Rvalue::SlotOf(Local(1))),
            assign(4, Rvalue::Offset(op(3), 1)),
            Stmt::Store {
                slot: op(4),
                value: op(0),
                repr: Repr::Scalar,
            },
        ])],
    );
    for (word, grouped) in [(1, false), (2, true)] {
        f.locals[word] = decl(Repr::Scalar, true);
        f.locals[word].grouped = grouped;
    }
    f
}

#[test]
fn a_pointer_to_a_value_writes_and_reads_each_of_its_words() {
    let f = a_store_into_the_second_word();
    let stage = Stage::of(&f, &[0], &|_, _| true);
    for word in [Local(1), Local(2)] {
        assert!(stage.writes.contains(&word), "{word} is written");
        assert!(stage.reads.contains(&word), "{word} is read");
    }
    let sites = Sites::of(&f);
    assert_eq!(sites.reads[2], [(0, Some(0))]);
}

#[test]
fn a_pointer_to_a_value_leaves_the_local_before_it_alone() {
    let mut f = a_store_into_the_second_word();
    f.locals[2].grouped = false;
    f.blocks[0].stmts[0] = assign(3, Rvalue::SlotOf(Local(2)));
    f.blocks[0].stmts[1] = assign(4, Rvalue::Use(op(3)));
    f.blocks[0]
        .stmts
        .push(assign(3, Rvalue::Use(Operand::word(0))));
    let stage = Stage::of(&f, &[0], &|_, _| true);
    assert!(!stage.writes.contains(&Local(1)) && !stage.reads.contains(&Local(1)));
}
