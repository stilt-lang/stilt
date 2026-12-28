#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Formula {
    Constant { value: bool },
    Atom { name: String },
    Not { inner: Box<Formula> },
    And { left: Box<Formula>, right: Box<Formula> },
    Or { left: Box<Formula>, right: Box<Formula> },
}

use Formula::{And, Constant, Not, Or};

pub fn simplify(formula: &Formula) -> Formula {
    match formula {
        Not { inner } => match simplify(inner) {
            Constant { value } => Constant { value: !value },
            Not { inner } => *inner,
            x => Not { inner: Box::new(x) },
        },
        And { left, right } => match (simplify(left), simplify(right)) {
            (Constant { value: false }, _) | (_, Constant { value: false }) => {
                Constant { value: false }
            }
            (Constant { value: true }, x) | (x, Constant { value: true }) => x,
            (x, y) if x == y => x,
            (x, y) => And { left: Box::new(x), right: Box::new(y) },
        },
        Or { left, right } => match (simplify(left), simplify(right)) {
            (Constant { value: true }, _) | (_, Constant { value: true }) => {
                Constant { value: true }
            }
            (Constant { value: false }, x) | (x, Constant { value: false }) => x,
            (x, y) if x == y => x,
            (x, y) => Or { left: Box::new(x), right: Box::new(y) },
        },
        _ => formula.clone(),
    }
}
