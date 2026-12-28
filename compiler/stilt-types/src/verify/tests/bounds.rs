//! The bounds that a large body keeps, against facts.large-bodies as it is written: each time
//! facts are added, the whole set is closed, then every fact between two terms neither of which
//! is zero is dropped.

use super::super::dbm::{Facts, INF, ZERO, plus};

const N: usize = 5;

/// A set over zero and the terms 1 to 4, every pair in a table, which each change closes and
/// drops as the paragraph says.
#[derive(Clone)]
struct Written {
    c: [[i128; N]; N],
    nonzero: [bool; N],
    bottom: bool,
}

impl Written {
    fn new() -> Self {
        let mut c = [[INF; N]; N];
        for (i, row) in c.iter_mut().enumerate() {
            row[i] = 0;
        }
        Self {
            c,
            nonzero: [false; N],
            bottom: false,
        }
    }

    fn close(&mut self) {
        loop {
            for k in 0..N {
                for i in 0..N {
                    for j in 0..N {
                        self.c[i][j] = self.c[i][j].min(plus(self.c[i][k], self.c[k][j]));
                    }
                }
            }
            self.bottom = (0..N).any(|i| self.c[i][i] < 0);
            let steps = (1..N).filter(|&t| self.nonzero[t] && !self.bottom);
            let steps: Vec<(usize, usize)> = steps
                .flat_map(|t| [(t, 0), (0, t)])
                .filter(|&(i, j)| self.c[i][j] == 0)
                .collect();
            if steps.is_empty() {
                break;
            }
            for (i, j) in steps {
                self.c[i][j] = -1;
            }
        }
        for i in 1..N {
            for j in 1..N {
                self.c[i][j] = if i == j { 0 } else { INF };
            }
        }
    }

    /// The set's greatest `c` with another's pair by pair, or the widening of facts.widening.
    fn with(&self, other: &Self, c: impl Fn(i128, i128) -> i128) -> Self {
        let mut out = self.clone();
        for i in 0..N {
            for j in 0..N {
                out.c[i][j] = c(self.c[i][j], other.c[i][j]);
            }
            out.nonzero[i] = self.nonzero[i] && other.nonzero[i];
        }
        out
    }
}

fn agree(kept: &Facts, written: &Written) -> bool {
    kept.is_bottom() == written.bottom
        && (written.bottom
            || (1..N).zip(1..).all(|(i, t)| {
                kept.get(t, ZERO) == written.c[i][0]
                    && kept.get(ZERO, t) == written.c[0][i]
                    && kept.is_nonzero(t) == written.nonzero[i]
                    && (1..N)
                        .zip(1..)
                        .all(|(j, u)| kept.get(t, u) == written.c[i][j])
            }))
}

/// Numbers of a seeded generator, each below the bound it is asked for.
fn numbers(mut state: u64) -> impl FnMut(u32) -> u32 {
    move |below| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state % u64::from(below)).unwrap_or(0)
    }
}

/// Adds a fact, or makes a term non-zero, in both.
fn change(next: &mut impl FnMut(u32) -> u32, kept: &mut Facts, written: &mut Written) {
    let (t, u, bound) = (next(5), next(5), i128::from(next(12)) - 5);
    let (row, column) = (t as usize, u as usize);
    if next(6) == 0 && t != ZERO {
        kept.mark_nonzero(t);
        written.nonzero[row] = true;
    } else if t != u {
        kept.assume(t, u, bound);
        written.c[row][column] = written.c[row][column].min(bound);
    }
    written.close();
}

#[test]
fn a_large_body_keeps_the_bounds_that_closing_every_pair_gives() {
    let mut next = numbers(0x9e37_79b9_7f4a_7c15);
    let same: &dyn Fn(u32) -> u32 = &|t| t;
    let thresholds = [-3, 0, 1, 4];
    let mut reached = 0;
    for _ in 0..20_000 {
        let mut sets = [(); 2].map(|()| (Facts::over((0..5).collect(), true), Written::new()));
        for (kept, written) in &mut sets {
            for _ in 0..next(10) {
                change(&mut next, kept, written);
                assert!(agree(kept, written), "{kept:?}");
                if written.bottom {
                    break;
                }
            }
        }
        let [(a, x), (b, y)] = &sets;
        if x.bottom || y.bottom {
            continue;
        }
        reached += 1;
        let joined = Facts::merge((0..5).collect(), &[(a, same), (b, same)]);
        let mut wrote = x.with(y, i128::max);
        wrote.close();
        assert!(agree(&joined, &wrote), "the join of {a:?} and {b:?}");
        let mut widened = a.widen(&joined, &thresholds);
        let mut wide = x.with(&wrote, |last, c| {
            let least = || thresholds.iter().copied().find(|&t| t >= c);
            if c > last {
                least().unwrap_or(INF)
            } else {
                last
            }
        });
        assert!(agree(&widened, &wide), "{a:?} widened by {joined:?}");
        widened.close();
        wide.close();
        assert!(agree(&widened, &wide), "{a:?} widened by {joined:?}");
    }
    assert!(reached > 5000, "{reached} pairs of sets were reached");
}

#[test]
fn a_large_body_drops_and_adds_terms_apart_from_the_others() {
    let mut f = Facts::new(true);
    for t in 1..4 {
        f.add_term(t);
        f.assume(t, ZERO, i128::from(t));
        f.assume(ZERO, t, i128::from(t));
    }
    f.mark_nonzero(3);
    f.keep(&|t| t != 2);
    assert_eq!(f.terms(), [ZERO, 1, 3]);
    assert_eq!(f.bounds(1), (Some(-1), Some(1)));
    assert_eq!(f.bounds(2), (None, None));
    assert_eq!(f.bounds(3), (Some(-3), Some(3)));
    assert!(f.is_nonzero(3));
}
