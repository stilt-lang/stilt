//! The time that a check takes on many columns.

use super::super::usefulness::useful;
use super::super::{Ctor, Pat, wilds};
use super::{decls, types};
use crate::ty::Ty;

/// The arms of a `match` on `n` columns and two more, all of type `bool`: for each of the `n`,
/// `true` with the first of the two `true`, and `false` with the second `true`, then an arm for
/// each of the two `false`. They cover every value, and none can be left out.
fn arms(n: usize) -> Vec<Vec<Pat>> {
    let is = |b: bool| Pat::Ctor(Ctor::Bool(b), Vec::new());
    let arm = |given: &[(usize, bool)]| {
        let mut arm = wilds(n + 2);
        for &(column, b) in given {
            arm[column] = is(b);
        }
        arm
    };
    let mut arms: Vec<_> = (0..n)
        .flat_map(|i| {
            [
                arm(&[(i, true), (n, true)]),
                arm(&[(i, false), (n + 1, true)]),
            ]
        })
        .collect();
    arms.extend([arm(&[(n, false)]), arm(&[(n + 1, false)])]);
    arms
}

#[test]
fn many_columns_take_no_time_that_doubles() {
    // Both values of a column leave the same few kinds of rows for the columns after it. A
    // search that asked about them again for each value would take 2^90 steps, so this test ends
    // only if it doesn't. The questions it keeps hold more patterns than `KEPT`, so it must also
    // go on finding them once it has forgotten some.
    let n = 90;
    let decls = decls();
    let (cx, tys) = (types(&decls), vec![Ty::bool(); n + 2]);
    let mut rows = arms(n);
    assert_eq!(useful(cx, &tys, &rows, &wilds(n + 2)), None);
    // Without the last arm, one of the two columns is `false` where no other arm matches.
    rows.pop();
    assert!(useful(cx, &tys, &rows, &wilds(n + 2)).is_some());
}
