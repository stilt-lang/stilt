//! Format specs (std.width-fill-and-alignment, std.precision, std.integer-kinds,
//! std.scientific-notation and std.format-special-values): the text of a splice whose spec gives it
//! a kind, a precision or a width.
//!
//! The compiler passes a spec as two words: the fill, the alignment and the kind in the first,
//! as `fill << 16 | align << 8 | kind`, where an alignment or a kind of 0 is none; and the
//! width and the precision in the second, as `width << 32 | precision`, where a precision of
//! `0xffff_ffff` is none.

use crate::show::{self, F32, float_of, shortest, sign, special};
use crate::text;

/// A spec's kind for a value that is no number, whose text the caller passes.
const NOT_A_NUMBER: u64 = 255;
const NO_PRECISION: u64 = 0xffff_ffff;

struct Spec {
    fill: char,
    align: u8,
    kind: u8,
    width: usize,
    precision: Option<usize>,
}

impl Spec {
    fn of(first: u64, second: u64) -> Self {
        let precision = second & 0xffff_ffff;
        Spec {
            fill: char::from_u32((first >> 16) as u32).unwrap_or(' '),
            align: (first >> 8 & 0xff) as u8,
            kind: (first & 0xff) as u8,
            width: usize::try_from(second >> 32).unwrap_or(0),
            precision: (precision != NO_PRECISION).then(|| usize::try_from(precision).unwrap_or(0)),
        }
    }
}

/// A splice of an integer `value` of kind `kind`, as `show` numbers them, formatted by its
/// spec. The compiler picks an entry point by the splice's type and spec, so that a program
/// that formats only integers links no float formatting, and one that formats floats only to a
/// precision links none of the search for their shortest digits.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_rt_format_int(
    kind: u64,
    value: u64,
    first: u64,
    second: u64,
) -> u64 {
    let spec = Spec::of(first, second);
    text::from(&pad(&spec, true, &int(&spec, kind, value)))
}

/// A splice of a float `value`, as its bits, of kind `kind`, formatted by a spec that gives no
/// precision.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_rt_format_float(
    kind: u64,
    value: u64,
    first: u64,
    second: u64,
) -> u64 {
    let spec = Spec::of(first, second);
    let body = shortest_digits(&spec, kind, float_of(kind, value));
    text::from(&pad(&spec, true, &body))
}

/// A splice of a float `value`, as its bits, of kind `kind`, formatted by a spec that gives a
/// precision.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_rt_format_float_exact(
    kind: u64,
    value: u64,
    first: u64,
    second: u64,
) -> u64 {
    let spec = Spec::of(first, second);
    let precision = spec.precision.unwrap_or(0);
    let body = exact_digits(&spec, precision, float_of(kind, value));
    text::from(&pad(&spec, true, &body))
}

/// A splice of a value that is no number, whose text is the string `shown`, padded by its spec.
///
/// # Safety
///
/// `shown` is a live string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_rt_format_text(shown: u64, first: u64, second: u64) -> u64 {
    // SAFETY: the caller guarantees the text is a live string.
    let shown = unsafe { text::text(&shown) };
    text::from(&pad(&Spec::of(first, second), false, shown))
}

/// A splice formatted by its spec, as the entry points above give it, of a number `value` of
/// kind `kind`, or of the text `shown` when `kind` is 255.
pub(crate) fn formatted(kind: u64, value: u64, shown: &str, first: u64, second: u64) -> String {
    let spec = Spec::of(first, second);
    let body = if kind == NOT_A_NUMBER {
        shown.to_owned()
    } else if kind >= F32 {
        float(&spec, kind, float_of(kind, value))
    } else {
        int(&spec, kind, value)
    };
    pad(&spec, kind != NOT_A_NUMBER, &body)
}

/// std.integer-kinds: an integer in hexadecimal, octal or binary, a negative one as its two's
/// complement at its type's width, and otherwise in decimal.
fn int(spec: &Spec, kind: u64, value: u64) -> String {
    let bits = [8, 16, 32, 64][usize::try_from(kind % 4).unwrap_or(3)];
    let m = if bits == 64 {
        value
    } else {
        value & ((1 << bits) - 1)
    };
    match spec.kind {
        b'x' => format!("{m:x}"),
        b'X' => format!("{m:X}"),
        b'o' => format!("{m:o}"),
        b'b' => format!("{m:b}"),
        _ => show::int(kind, value),
    }
}

/// std.precision, std.scientific-notation and std.format-special-values: a float in scientific or
/// fixed notation, or as `show` prints it.
fn float(spec: &Spec, kind: u64, x: f64) -> String {
    match spec.precision {
        Some(precision) => exact_digits(spec, precision, x),
        None => shortest_digits(spec, kind, x),
    }
}

/// std.precision and std.scientific-notation: a float with exactly `precision` digits after the
/// point, in scientific or fixed notation, rounding the exact value half to even.
fn exact_digits(spec: &Spec, precision: usize, x: f64) -> String {
    match special(x) {
        Some(s) => s.to_owned(),
        None if spec.kind == b'e' => format!("{x:.precision$e}"),
        None => format!("{x:.precision$}"),
    }
}

/// std.scientific-notation: a float with the shortest digits that read back as it, in the form
/// `d.ddde±k` of numbers.float-notation, or as `show` prints it.
fn shortest_digits(spec: &Spec, kind: u64, x: f64) -> String {
    if spec.kind != b'e' {
        return show::float(kind, x);
    }
    if let Some(s) = special(x) {
        return s.to_owned();
    }
    if x == 0.0 {
        return format!("{}0e0", sign(x));
    }
    let (digits, k) = shortest(kind, x.abs());
    let (first, rest) = digits.split_at(1);
    let point = if rest.is_empty() {
        String::new()
    } else {
        format!(".{rest}")
    };
    format!("{}{first}{point}e{}", sign(x), k - 1)
}

/// std.width-fill-and-alignment: the text padded to the spec's width, counted in Unicode scalar
/// values. Numbers align right and everything else left, unless the spec says, and centred text
/// puts the extra fill on the right.
fn pad(spec: &Spec, number: bool, body: &str) -> String {
    let pad = spec.width.saturating_sub(body.chars().count());
    if pad == 0 {
        return body.to_owned();
    }
    let fill = |n: usize| std::iter::repeat_n(spec.fill, n).collect::<String>();
    let align = match spec.align {
        0 if number => b'>',
        0 => b'<',
        a => a,
    };
    match align {
        b'>' => format!("{}{body}", fill(pad)),
        b'^' => format!("{}{body}{}", fill(pad / 2), fill(pad - pad / 2)),
        _ => format!("{body}{}", fill(pad)),
    }
}

/// The functions of this module that compiled code calls, by name.
pub(crate) fn symbols() -> Vec<(&'static str, *const u8)> {
    crate::exports![
        stilt_rt_format_int,
        stilt_rt_format_float,
        stilt_rt_format_float_exact,
        stilt_rt_format_text,
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec(kind: u8, width: usize, precision: Option<usize>) -> Spec {
        Spec {
            fill: '*',
            align: 0,
            kind,
            width,
            precision,
        }
    }

    #[test]
    fn integers_in_other_bases_show_their_twos_complement() {
        assert_eq!(int(&spec(b'x', 0, None), 3, u64::MAX), "ffffffffffffffff");
        assert_eq!(int(&spec(b'x', 0, None), 0, u64::MAX), "ff");
        assert_eq!(int(&spec(b'b', 0, None), 3, 0), "0");
        assert_eq!(int(&spec(b'X', 0, None), 7, 255), "FF");
    }

    #[test]
    fn precision_rounds_the_exact_value_half_to_even() {
        assert_eq!(float(&spec(0, 0, Some(2)), 9, -0.001), "-0.00");
        assert_eq!(float(&spec(0, 0, Some(0)), 9, 2.5), "2");
        assert_eq!(float(&spec(b'e', 0, Some(2)), 9, 12345.0), "1.23e4");
        assert_eq!(float(&spec(b'e', 0, None), 9, -0.0), "-0e0");
        assert_eq!(float(&spec(b'e', 0, Some(1)), 9, 0.0), "0.0e0");
        assert_eq!(float(&spec(b'e', 0, None), 9, 1500.0), "1.5e3");
    }

    #[test]
    fn centred_text_puts_the_extra_fill_on_the_right() {
        let mut s = spec(0, 4, None);
        s.align = b'^';
        assert_eq!(pad(&s, true, "7"), "*7**");
        assert_eq!(pad(&spec(0, 3, None), true, "7"), "**7");
        assert_eq!(pad(&spec(0, 3, None), false, "é"), "é**");
    }
}
