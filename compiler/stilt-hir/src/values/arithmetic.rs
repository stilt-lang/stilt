//! The integer operators on known values (declarations.constant-arithmetic): each gives what it
//! gives in a body (numbers.integer-panics, numbers.wrapping, numbers.shifts and
//! numbers.bitwise-operators), or the panic it would end in.

use crate::hir::BinaryOp;

/// An integer type, by its width and its sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntType {
    bits: u32,
    signed: bool,
}

/// The panic that an operation would end in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The result is out of the type's range. It is this one, where it is known and is what
    /// doesn't fit.
    Overflow(Option<i128>),
    /// A division or a remainder by zero.
    DivideByZero,
    /// A shift by this amount, negative or at least the type's width.
    ShiftAmount(i128),
}

impl IntType {
    /// The integer type of this name.
    #[must_use]
    pub fn of(name: &str) -> Option<Self> {
        let bits = match name {
            "i8" | "u8" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return None,
        };
        Some(Self {
            bits,
            signed: name.starts_with('i'),
        })
    }

    /// The type's smallest and greatest values.
    #[must_use]
    pub fn range(self) -> (i128, i128) {
        if self.signed {
            let half = 1i128 << (self.bits - 1);
            (-half, half - 1)
        } else {
            (0, (1i128 << self.bits) - 1)
        }
    }

    /// The type's width, in bits.
    #[must_use]
    pub fn bits(self) -> u32 {
        self.bits
    }

    fn checked(self, n: Option<i128>) -> Result<i128, Fault> {
        let (low, high) = self.range();
        match n {
            Some(n) if low <= n && n <= high => Ok(n),
            _ => Err(Fault::Overflow(n)),
        }
    }

    /// The value of the type whose bits are the low bits of `n` (numbers.wrapping).
    fn wrapped(self, n: i128) -> i128 {
        let low = n & ((1i128 << self.bits) - 1);
        let (_, high) = self.range();
        if low > high {
            low - (1i128 << self.bits)
        } else {
            low
        }
    }

    /// `-a`.
    ///
    /// # Errors
    ///
    /// When it overflows.
    pub fn negated(self, a: i128) -> Result<i128, Fault> {
        self.checked(Some(-a))
    }

    /// `!a`, bit by bit.
    #[must_use]
    pub fn complement(self, a: i128) -> i128 {
        self.wrapped(!a)
    }

    /// `a op b`, for values of this type, or for a shift, whose amount `b` may have another, or
    /// `None` when `op` is no integer operator.
    #[must_use]
    pub fn operate(self, op: BinaryOp, a: i128, b: i128) -> Option<Result<i128, Fault>> {
        use BinaryOp as B;
        Some(match op {
            B::Add => self.checked(Some(a + b)),
            B::Sub => self.checked(Some(a - b)),
            B::Mul => self.checked(a.checked_mul(b)),
            B::Div | B::Rem if b == 0 => Err(Fault::DivideByZero),
            // `MIN % -1` panics as `MIN / -1` does, though its result would fit.
            B::Div | B::Rem => match self.checked(Some(a / b)) {
                Err(_) if op == B::Rem => Err(Fault::Overflow(None)),
                Ok(_) if op == B::Rem => Ok(a % b),
                quotient => quotient,
            },
            B::AddWrap => Ok(self.wrapped(a + b)),
            B::SubWrap => Ok(self.wrapped(a - b)),
            B::MulWrap => Ok(self.wrapped(a.wrapping_mul(b))),
            B::Shl | B::Shr => match u32::try_from(b).ok().filter(|&n| n < self.bits) {
                None => Err(Fault::ShiftAmount(b)),
                Some(n) if op == B::Shl => Ok(self.wrapped(a << n)),
                Some(n) => Ok(a >> n),
            },
            B::BitAnd => Ok(a & b),
            B::BitOr => Ok(a | b),
            B::BitXor => Ok(a ^ b),
            B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge | B::And | B::Or => return None,
        })
    }
}

/// Whether `op` is an integer operator of a constant expression
/// (declarations.constant-arithmetic).
#[must_use]
pub fn is_integer_operator(op: BinaryOp) -> bool {
    use BinaryOp as B;
    !matches!(
        op,
        B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge | B::And | B::Or
    )
}

#[cfg(test)]
mod tests {
    use super::{Fault, IntType};
    use crate::hir::BinaryOp as B;

    /// Every operator on every pair of values of `$ty`, against Rust's own, whose integers wrap,
    /// divide and shift as Stilt's do.
    macro_rules! every_pair {
        ($ty:ty, $name:literal) => {{
            let t = IntType::of($name).expect("an integer type");
            let fits = |n: Option<$ty>| n.map(i128::from);
            for a in <$ty>::MIN..=<$ty>::MAX {
                for b in <$ty>::MIN..=<$ty>::MAX {
                    let by = u32::try_from(b).unwrap_or(u32::MAX);
                    let expected = [
                        (B::Add, fits(a.checked_add(b))),
                        (B::Sub, fits(a.checked_sub(b))),
                        (B::Mul, fits(a.checked_mul(b))),
                        (B::Div, fits(a.checked_div(b))),
                        (B::Rem, fits(a.checked_rem(b))),
                        (B::AddWrap, fits(Some(a.wrapping_add(b)))),
                        (B::SubWrap, fits(Some(a.wrapping_sub(b)))),
                        (B::MulWrap, fits(Some(a.wrapping_mul(b)))),
                        (B::Shl, fits(a.checked_shl(by))),
                        (B::Shr, fits(a.checked_shr(by))),
                        (B::BitAnd, fits(Some(a & b))),
                        (B::BitOr, fits(Some(a | b))),
                        (B::BitXor, fits(Some(a ^ b))),
                    ];
                    for (op, result) in expected {
                        let found = t.operate(op, a.into(), b.into()).expect("an operator");
                        assert_eq!(found.ok(), result, "{a} {op:?} {b}");
                    }
                }
                assert_eq!(t.negated(a.into()).ok(), fits(a.checked_neg()), "-{a}");
                assert_eq!(t.complement(a.into()), i128::from(!a), "!{a}");
            }
        }};
    }

    #[test]
    fn every_operator_gives_what_it_gives_in_a_body() {
        every_pair!(i8, "i8");
        every_pair!(u8, "u8");
    }

    #[test]
    fn the_widest_types_keep_every_bit() {
        let (i, u) = (IntType::of("i64").unwrap(), IntType::of("u64").unwrap());
        let (low, high, top) = (i64::MIN.into(), i64::MAX.into(), u64::MAX.into());
        // The product of the greatest `u64` by itself has more bits than an `i128`.
        assert_eq!(
            u.operate(B::Mul, top, top),
            Some(Err(Fault::Overflow(None)))
        );
        assert_eq!(
            i.operate(B::Mul, low, low),
            Some(Err(Fault::Overflow(Some(1 << 126))))
        );
        assert_eq!(u.operate(B::MulWrap, top, top), Some(Ok(1)));
        assert_eq!(u.operate(B::Shl, top, 63), Some(Ok(1 << 63)));
        assert_eq!(i.operate(B::MulWrap, high, high), Some(Ok(1)));
        assert_eq!(i.operate(B::Shl, 1, 63), Some(Ok(low)));
        assert_eq!(i.operate(B::Rem, low, -1), Some(Err(Fault::Overflow(None))));
        assert_eq!(
            i.operate(B::Shr, low, 64),
            Some(Err(Fault::ShiftAmount(64)))
        );
        assert_eq!(i.operate(B::Div, low, 0), Some(Err(Fault::DivideByZero)));
    }
}
