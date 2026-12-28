//! The branches of `a && b`: each condition is tested once, and a jump back to a lone branch stays a
//! jump, since it polls the stop flag of a watched run.

use super::{assign, branch, function, goto, op, prim, ret};
use crate::mir::{BlockId, Function, ParamMode, Prim, Rvalue, Terminator};
use crate::opt::optimize;

/// The blocks of `a && b` as lowering gives them, where `_1` and `_2` are the booleans `a`
/// and `!b`: block 0 copies `a` into `_3` and branches on it, block 1 computes `b` into `_3`,
/// and block 2 branches on `_3` to block 3 when both hold and to block 4 otherwise.
fn and_then(back: bool) -> Function {
    let both = branch(Vec::new(), 3, 3, 4);
    let mut blocks = vec![
        branch(vec![assign(3, Rvalue::Use(op(1)))], 1, 1, 2),
        goto(
            vec![
                prim(4, Prim::BoolNot, &[op(2)]),
                assign(3, Rvalue::Use(op(4))),
            ],
            2,
        ),
        both,
        ret(Vec::new()),
        ret(Vec::new()),
    ];
    if back {
        // The lone branch comes before the block that jumps to it.
        blocks.swap(1, 2);
        blocks[0].term = Terminator::Branch {
            cond: op(1),
            then: BlockId(2),
            otherwise: BlockId(1),
        };
        blocks[2].term = Terminator::Goto(BlockId(1));
    }
    function(&[ParamMode::Borrowed, ParamMode::Borrowed], 2, &[], blocks)
}

#[test]
fn the_branches_of_and_test_each_condition_once() {
    let mut f = and_then(false);
    optimize(&mut f);
    // The lone branch is gone; `a` false leads out at once, and `b` is tested by its block.
    let exits: Vec<&Terminator> = f.blocks.iter().map(|b| &b.term).collect();
    assert_eq!(f.blocks.len(), 4, "{exits:?}");
    assert_eq!(
        f.blocks[0].term,
        Terminator::Branch {
            cond: op(1),
            then: BlockId(1),
            otherwise: BlockId(3),
        }
    );
    // A branch on `!b` branches on `b`, its outcomes swapped.
    assert_eq!(
        f.blocks[1].term,
        Terminator::Branch {
            cond: op(2),
            then: BlockId(3),
            otherwise: BlockId(2),
        }
    );
}

#[test]
fn a_jump_back_to_a_lone_branch_stays_a_jump() {
    // A jump back polls the stop flag of a watched run.
    let mut f = and_then(true);
    optimize(&mut f);
    assert_eq!(f.blocks[2].term, Terminator::Goto(BlockId(1)));
}
