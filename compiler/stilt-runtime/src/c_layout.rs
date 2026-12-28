//! How C holds the values of a type (c.records), as compiled code describes it to the natives of
//! `std.c` in place of the type's shape (`stilt_mir::lower::foreign` builds it). Compiled code
//! holds such a value as one word for each number, `bool` or address in it, in their order.
//!
//! A description is one word: under [`KINDS`], the kind of one number, `bool` or address, and
//! otherwise the address of a static data object, whose fields are
//!
//! - for a struct, the number of its members, its size with addresses of 8 bytes and of 4, the
//!   words of its value, then for each member its offset with addresses of 8 bytes and of 4, and
//!   its description;
//! - for an array, 0, the same sizes and words, then the number of its elements and their
//!   description.
//!
//! `offset`, which only moves an address, is given the first three fields alone.

use crate::layout::{SHAPE_SIGNED, SHAPE_SIZE_SHIFT};
use crate::object::{Header, data_field};
use crate::shape::{Shape, stilt_rt_shape_parts};

/// The first word that is an address and no kind. The kinds are those of `stilt_mir`'s
/// `NumKind::code`, then [`BOOL`] and [`ADDRESS`].
const KINDS: u64 = 12;
const I8: u64 = 0;
const I16: u64 = 1;
const I32: u64 = 2;
const U8: u64 = 4;
const U16: u64 = 5;
const U32: u64 = 6;
const F32: u64 = 8;
const BOOL: u64 = 10;
const ADDRESS: u64 = 11;

/// The shape of a number of 8 bytes, or of an address.
const SCALAR: Shape = Shape::word(false);

/// The width of the target's addresses, in bytes.
const WIDTH: usize = size_of::<usize>();

/// How C holds the values of a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Layout(pub(crate) u64);

impl Layout {
    /// Field `i` of the description of a struct or an array.
    ///
    /// # Safety
    ///
    /// The description is a data object with more than `i` fields.
    unsafe fn field(self, i: usize) -> u64 {
        // SAFETY: as the caller guarantees; the object is static data.
        unsafe { data_field(self.0 as usize as *mut Header, i).read() }
    }

    /// The field that holds a size or an offset for the target, of the pair that starts at `i`.
    ///
    /// # Safety
    ///
    /// As for [`Layout::field`], for the pair.
    unsafe fn sized(self, i: usize) -> usize {
        // SAFETY: as the caller guarantees.
        let bytes = unsafe { self.field(if WIDTH == 8 { i } else { i + 1 }) };
        // An offset of a value that the target's memory can't hold is of no use to it.
        usize::try_from(bytes).unwrap_or(usize::MAX)
    }

    /// The bytes of a value, a multiple of its alignment.
    pub(crate) fn size(self) -> usize {
        match self.0 {
            I8 | U8 | BOOL => 1,
            I16 | U16 => 2,
            I32 | U32 | F32 => 4,
            ADDRESS => WIDTH,
            0..KINDS => 8,
            // SAFETY: every other description is a data object with a size.
            _ => unsafe { self.sized(1) },
        }
    }

    /// The words that hold a value in compiled code.
    pub(crate) fn words(self) -> usize {
        match self.0 {
            0..KINDS => 1,
            // SAFETY: a description other than `offset`'s holds the words of its value.
            _ => usize::try_from(unsafe { self.field(3) }).expect("a value that memory holds"),
        }
    }

    /// The shape of the elements of a list of these values.
    pub(crate) fn shape(self) -> Shape {
        let signed = |bytes: u64| Shape(bytes << SHAPE_SIZE_SHIFT | SHAPE_SIGNED);
        match self.0 {
            U8 | BOOL => Shape::unsigned(1),
            U16 => Shape::unsigned(2),
            U32 | F32 => Shape::unsigned(4),
            I8 => signed(1),
            I16 => signed(2),
            I32 => signed(4),
            _ => match self.words() {
                1 => SCALAR,
                n => {
                    let parts = [n as u64, SCALAR.0];
                    // SAFETY: the array is one pair.
                    Shape(unsafe { stilt_rt_shape_parts(parts.as_ptr() as usize as u64, 1) })
                }
            },
        }
    }

    /// Whether a list holds its elements as C does, but for what `bool` may be: a list of
    /// numbers, of `bool`s, or of addresses where they are as wide as a word.
    pub(crate) fn in_place(self) -> bool {
        self.0 < ADDRESS || (self.0 == ADDRESS && WIDTH == 8)
    }

    /// Whether it is `bool`.
    pub(crate) fn is_bool(self) -> bool {
        self.0 == BOOL
    }

    /// Reads the value at `at` into the words at `to`. A byte other than 0 is `true`
    /// (c.element-types).
    ///
    /// # Safety
    ///
    /// `at` holds a value as C does, and `to` has room for its words.
    pub(crate) unsafe fn read(self, at: *const u8, to: *mut u64) {
        // SAFETY: as the caller guarantees, for each part of the value.
        unsafe {
            if self.0 < KINDS {
                return read_all(self.0, at, to, 1);
            }
            let members = self.field(0);
            if members == 0 {
                let (n, each) = self.elements();
                if each.0 < KINDS {
                    return read_all(each.0, at, to, n);
                }
                let (size, words) = (each.size(), each.words());
                for i in 0..n {
                    each.read(at.add(i * size), to.add(i * words));
                }
                return;
            }
            let mut to = to;
            for i in 0..members as usize {
                let (offset, member) = self.member(i);
                member.read(at.add(offset), to);
                to = to.add(member.words());
            }
        }
    }

    /// Writes the value of the words at `from` at `at`, the bytes that none of its parts holds
    /// as 0 (c.records).
    ///
    /// # Safety
    ///
    /// `from` holds the words of a value, and `at` has room for it.
    pub(crate) unsafe fn write(self, at: *mut u8, from: *const u64) {
        // SAFETY: as the caller guarantees.
        unsafe {
            if self.0 >= KINDS {
                at.write_bytes(0, self.size());
            }
            self.fill(at, from);
        }
    }

    /// Writes the parts of a value over memory that holds zeros.
    ///
    /// # Safety
    ///
    /// As for [`Layout::write`].
    pub(crate) unsafe fn fill(self, at: *mut u8, from: *const u64) {
        // SAFETY: as the caller guarantees, for each part of the value.
        unsafe {
            if self.0 < KINDS {
                return write_all(self.size(), at, from, 1);
            }
            let members = self.field(0);
            if members == 0 {
                let (n, each) = self.elements();
                let (size, words) = (each.size(), each.words());
                if each.0 < KINDS {
                    return write_all(size, at, from, n);
                }
                for i in 0..n {
                    each.fill(at.add(i * size), from.add(i * words));
                }
                return;
            }
            let mut from = from;
            for i in 0..members as usize {
                let (offset, member) = self.member(i);
                member.fill(at.add(offset), from);
                from = from.add(member.words());
            }
        }
    }

    /// The number of an array's elements, and how C holds each.
    ///
    /// # Safety
    ///
    /// The description is an array's.
    unsafe fn elements(self) -> (usize, Layout) {
        // SAFETY: as the caller guarantees.
        unsafe { (self.field(4) as usize, Layout(self.field(5))) }
    }

    /// Where member `i` of a struct stands, and how C holds it.
    ///
    /// # Safety
    ///
    /// The description is that of a struct of more than `i` members.
    unsafe fn member(self, i: usize) -> (usize, Layout) {
        // SAFETY: as the caller guarantees.
        unsafe { (self.sized(4 + 3 * i), Layout(self.field(6 + 3 * i))) }
    }
}

/// Reads `n` numbers, `bool`s or addresses of `kind` from `at` on, each into a word of `to`.
///
/// # Safety
///
/// `at` holds the values, and `to` has room for as many words.
unsafe fn read_all(kind: u64, at: *const u8, to: *mut u64, n: usize) {
    /// Reads each value, which C may hold at any address, as `word` makes it a word.
    unsafe fn each<T>(at: *const u8, to: *mut u64, n: usize, word: impl Fn(T) -> u64) {
        let at = at.cast::<T>();
        for i in 0..n {
            // SAFETY: as the caller guarantees.
            unsafe { to.add(i).write(word(at.add(i).read_unaligned())) }
        }
    }
    // SAFETY: as the caller guarantees.
    unsafe {
        match kind {
            I8 => each(at, to, n, |x: i8| i64::from(x).cast_unsigned()),
            I16 => each(at, to, n, |x: i16| i64::from(x).cast_unsigned()),
            I32 => each(at, to, n, |x: i32| i64::from(x).cast_unsigned()),
            U8 => each(at, to, n, |x: u8| u64::from(x)),
            U16 => each(at, to, n, |x: u16| u64::from(x)),
            U32 | F32 => each(at, to, n, |x: u32| u64::from(x)),
            BOOL => each(at, to, n, |x: u8| u64::from(x != 0)),
            ADDRESS => each(at, to, n, |x: usize| x as u64),
            _ => each(at, to, n, |x: u64| x),
        }
    }
}

/// Writes the low `size` bytes of each of `n` words from `from` on, one after another from `at`
/// on, as C holds a number, a `bool` or an address on a little-endian target.
///
/// # Safety
///
/// `from` holds the words, and `at` has room for as many values.
unsafe fn write_all(size: usize, at: *mut u8, from: *const u64, n: usize) {
    /// Writes each word as `value` makes it a value.
    unsafe fn each<T>(at: *mut u8, from: *const u64, n: usize, value: impl Fn(u64) -> T) {
        let at = at.cast::<T>();
        for i in 0..n {
            // SAFETY: as the caller guarantees.
            unsafe { at.add(i).write_unaligned(value(from.add(i).read())) }
        }
    }
    // SAFETY: as the caller guarantees.
    unsafe {
        match size {
            1 => each(at, from, n, |x| x as u8),
            2 => each(at, from, n, |x| x as u16),
            4 => each(at, from, n, |x| x as u32),
            _ => each(at, from, n, |x| x),
        }
    }
}

#[cfg(test)]
mod tests;
