//! Which assignments keep the list that they replace, and whose copies take its memory.

use stilt_mir::FnRef;
use stilt_mir::mir::{
    Arg, Block, BlockId, Callee, Function, Local, LocalDecl, Operand, Param, ParamMode, Repr,
    Runtime, Rvalue, Stmt, Terminator,
};
use stilt_mir::shape;

use super::{Lists, Spare};

fn decl(repr: Repr, slot: bool) -> LocalDecl {
    LocalDecl {
        repr,
        slot,
        grouped: false,
        borrowed: false,
        var: false,
        name: None,
        shown: None,
    }
}

fn local(i: u32) -> Operand {
    Operand::Local(Local(i))
}

/// `var ys = xs; loop { ys = xs; ys[0] = 7 }`: `_1` is `xs`, `_2` the place of `ys`, `_3` a
/// pointer to it and `_4` an element's slot, of elements of shape `elem`. Block 1 assigns and
/// writes, then ends with `ends`; block 2 returns.
fn refilling_loop(elem: u64, ends: Terminator) -> Function {
    let elem = Operand::word(elem);
    let element = Rvalue::Runtime(Runtime::ListSlotAt, vec![local(3), Operand::word(0), elem]);
    Function {
        name: FnRef::Main,
        params: vec![Param {
            local: Local(1),
            mode: ParamMode::Borrowed,
        }],
        hidden: 1,
        results: 0,
        locals: vec![
            decl(Repr::Scalar, false),
            decl(Repr::Heap, false),
            decl(Repr::Heap, true),
            decl(Repr::Scalar, false),
            decl(Repr::Scalar, false),
        ],
        blocks: vec![
            Block {
                stmts: vec![
                    Stmt::Dup(Local(1)),
                    Stmt::Assign(Local(2), Rvalue::Use(local(1))),
                ],
                term: Terminator::Goto(BlockId(1)),
            },
            Block {
                stmts: vec![
                    Stmt::Dup(Local(1)),
                    Stmt::Drop(Local(2)),
                    Stmt::Assign(Local(2), Rvalue::Use(local(1))),
                    Stmt::Assign(Local(3), Rvalue::SlotOf(Local(2))),
                    Stmt::Assign(Local(4), element),
                    Stmt::Store {
                        slot: local(4),
                        value: Operand::word(7),
                        repr: Repr::Scalar,
                    },
                ],
                term: ends,
            },
            Block {
                stmts: vec![Stmt::Drop(Local(2))],
                term: Terminator::Return(Vec::new()),
            },
        ],
        broken: false,
        object: None,
    }
}

const NEXT_TURN: Terminator = Terminator::Goto(BlockId(1));

/// A call of a function that may allocate, then the next turn.
fn call() -> Terminator {
    Terminator::Call {
        callee: Callee::Direct(FnRef::Main),
        args: vec![Arg::Borrow(Operand::word(0))],
        dest: Vec::new(),
        next: BlockId(1),
        raised: None,
    }
}

fn spare(f: &Function) -> Option<Spare> {
    Spare::of(f, &Lists::new(f))
}

#[test]
fn a_list_assigned_and_written_in_each_turn_takes_the_memory_of_the_last_turns() {
    let f = refilling_loop(shape::word(false), NEXT_TURN);
    let spare = spare(&f).expect("the loop's assignment keeps the list it replaces");
    assert!(spare.keeps((1, 1)), "{spare:?}");
    assert!(!spare.keeps((2, 0)), "no list follows the last: {spare:?}");
    assert!(spare.serves(2) && !spare.serves(1), "{spare:?}");
    assert_eq!(spare.size, 8);
}

#[test]
fn a_list_assigned_once_is_released() {
    let f = refilling_loop(shape::word(false), Terminator::Goto(BlockId(2)));
    assert!(spare(&f).is_none());
}

#[test]
fn a_list_whose_elements_hold_heap_words_is_released() {
    let f = refilling_loop(shape::word(true), NEXT_TURN);
    assert!(spare(&f).is_none());
}

#[test]
fn a_list_replaced_by_one_that_nothing_else_holds_is_released() {
    // Without the reference that `Dup` takes, the assignment moves `xs`, which no write copies.
    let mut f = refilling_loop(shape::word(false), NEXT_TURN);
    f.blocks[1].stmts.remove(0);
    assert!(spare(&f).is_none());
}

#[test]
fn a_list_written_through_a_pointer_to_more_than_one_place_is_released() {
    // `_3` may point to `_5` too, so no copy is known to be of `ys`.
    let mut f = refilling_loop(shape::word(false), NEXT_TURN);
    f.locals.push(decl(Repr::Heap, true));
    let other = Stmt::Assign(Local(3), Rvalue::SlotOf(Local(5)));
    f.blocks[0].stmts.push(other);
    assert!(spare(&f).is_none());
}

#[test]
fn the_memory_is_released_before_a_call_and_where_the_function_returns() {
    let f = refilling_loop(shape::word(false), call());
    let kept = spare(&f).expect("the write follows the assignment");
    assert!(kept.released_before((1, 6)), "the call: {kept:?}");
    let stops = Terminator::Branch {
        cond: local(0),
        then: BlockId(1),
        otherwise: BlockId(2),
    };
    let kept = spare(&refilling_loop(shape::word(false), stops)).expect("the same");
    assert!(kept.released_before((2, 1)), "the return: {kept:?}");
    assert!(!kept.released_before((1, 6)), "the test: {kept:?}");
}

#[test]
fn a_list_is_released_when_other_code_runs_before_the_write() {
    // The write goes to a block after the call, which may need the memory.
    let mut f = refilling_loop(shape::word(false), call());
    let written = f.blocks[1].stmts.split_off(3);
    f.blocks.push(Block {
        stmts: written,
        term: NEXT_TURN,
    });
    let Terminator::Call { next, .. } = &mut f.blocks[1].term else {
        panic!("block 1 ends with the call");
    };
    *next = BlockId(3);
    assert!(spare(&f).is_none());
}
