//! Tests of reading and writing values as C holds them. The descriptions are written here as
//! `stilt_mir` makes them, and their expected bytes follow from c.records's rule.

use super::*;
use crate::layout::HEADER;

/// A static data object of the fields `fields`, as compiled code holds a description.
fn described(fields: &[u64]) -> Layout {
    let mut words = vec![0u64; HEADER as usize / 8];
    words.extend(fields);
    Layout(Box::leak(words.into_boxed_slice()).as_ptr() as u64)
}

/// `{ a: i8, b: Array<{ x: u16, y: bool }, 2>, c: c.Ptr<…> }`, with addresses of 8 bytes and of 4.
fn record() -> Layout {
    let pair = described(&[2, 4, 4, 2, 0, 0, U16, 2, 2, BOOL]);
    let pairs = described(&[0, 8, 8, 4, 2, pair.0]);
    described(&[3, 24, 16, 6, 0, 0, I8, 2, 2, pairs.0, 16, 12, ADDRESS])
}

#[test]
fn a_record_is_written_and_read_back() {
    let t = record();
    assert_eq!((t.size(), t.words()), (24, 6));
    let value = [(-2i64).cast_unsigned(), 0x1234, 1, 0x5678, 0, 0xabcd_ef01];
    let mut bytes = [0xffu8; 24];
    // SAFETY: the memory has room for the record, and the words are a value's.
    unsafe { t.write(bytes.as_mut_ptr(), value.as_ptr()) };
    let expected = [
        0xfe, 0, 0x34, 0x12, 1, 0, 0x78, 0x56, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xef, 0xcd, 0xab, 0,
        0, 0, 0,
    ];
    assert_eq!(bytes, expected);
    // A byte other than 0 or 1 is `true`, and what is between the fields isn't read.
    bytes[4] = 0x80;
    bytes[1] = 7;
    let mut words = [9u64; 6];
    // SAFETY: as above.
    unsafe { t.read(bytes.as_ptr(), words.as_mut_ptr()) };
    assert_eq!(words, value);
}

#[test]
fn a_number_is_read_at_any_address_and_written_in_its_width() {
    let mut bytes = [0xffu8; 9];
    let word = 0x1122_3344_8899_aabbu64;
    // SAFETY: the memory has room for each number after the first byte.
    unsafe {
        let at = bytes.as_mut_ptr().add(1);
        Layout(I32).write(at, &raw const word);
        assert_eq!(
            bytes,
            [0xff, 0xbb, 0xaa, 0x99, 0x88, 0xff, 0xff, 0xff, 0xff]
        );
        let mut read = 0;
        Layout(I32).read(bytes.as_ptr().add(1), &raw mut read);
        assert_eq!(
            read,
            i64::from(0x8899_aabbu32.cast_signed()).cast_unsigned()
        );
        Layout(U32).read(bytes.as_ptr().add(1), &raw mut read);
        assert_eq!(read, 0x8899_aabb);
    }
}

#[test]
fn a_list_holds_a_record_in_its_words_and_a_number_in_its_width() {
    assert_eq!(record().shape().size(), 48);
    assert!(!record().shape().counted() && !record().in_place());
    // One word is held by itself, as compiled code holds it.
    let one = described(&[1, 4, 4, 1, 0, 0, I32]);
    assert_eq!((one.size(), one.shape()), (4, Shape::word(false)));
    assert_eq!(
        (Layout(I16).shape().size(), Layout(I16).shape().signed()),
        (2, true)
    );
    assert_eq!(
        (Layout(F32).shape().size(), Layout(F32).shape().signed()),
        (4, false)
    );
    assert!(Layout(BOOL).in_place() && Layout(ADDRESS).shape() == Shape::word(false));
}
