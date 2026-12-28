//! The natives of `std.c`, and the prelude's `with_ptr`, `with_mut_ptr` and `with_c_str`
//! (c.module-std-c and c.lending-buffer). A `c.Ptr<T>` and a `c.Str` are one word, an address. A
//! `T` is read and written as C holds it, which compiled code describes in place of `T`'s shape
//! (`crate::c_layout`). A list of numbers holds its elements as C does, one after the other, so it
//! lends C the address of its first element. A list of C records, or of addresses narrower than a
//! word, lends a copy. `with_c_str` lends a NUL-terminated copy too. A copy is freed when the
//! closure returns. The ends of a program that calls a C function which isn't there, or which has
//! other types, are here too.

use crate::abi::{Ret, call1, call1_out};
use crate::c_layout::Layout;
use crate::list;
use crate::object::{Header, data_field};
use crate::shape::Shape;
use crate::text;

/// The bytes of `n` values of `size` bytes, or the end of the run as when memory runs out, which
/// it would.
fn bytes(n: usize, size: usize) -> usize {
    n.checked_mul(size)
        .filter(|&b| isize::try_from(b).is_ok())
        .unwrap_or_else(|| crate::panic::stilt_rt_out_of_memory())
}

/// The address lent for an empty list, which isn't 0 and which C may not read
/// (c.lending-buffer).
fn empty() -> u64 {
    std::ptr::NonNull::<u64>::dangling().as_ptr() as u64
}

/// The address of the first element of a list that holds its elements as C does.
///
/// # Safety
///
/// `xs` is a live list.
unsafe fn list_address(xs: *mut Header) -> u64 {
    // SAFETY: the caller guarantees the list; its first element is at the start of its memory.
    unsafe {
        if list::len(xs) == 0 {
            empty()
        } else {
            list::at(xs, 0) as u64
        }
    }
}

/// The elements of a list as C holds them, one after another, in memory of its own, which holds 0
/// between them (c.records). C aligns no value to more than a word.
///
/// # Safety
///
/// `xs` is a live list of elements that C holds as `t` says.
unsafe fn copied(xs: *mut Header, t: Layout) -> Vec<u64> {
    // SAFETY: the caller guarantees the list, and the copy has room for as many elements.
    unsafe {
        let (n, size) = (list::len(xs), t.size());
        let mut copy = vec![0u64; bytes(n, size).div_ceil(8)];
        let at = copy.as_mut_ptr().cast::<u8>();
        for i in 0..n {
            t.fill(at.add(i * size), list::at(xs, i).cast());
        }
        copy
    }
}

/// The address lent for a copy of a list's elements.
fn copy_address(copy: &mut [u64]) -> u64 {
    if copy.is_empty() {
        empty()
    } else {
        copy.as_mut_ptr() as u64
    }
}

/// Calls the closure `f` with the address `p`, its result going where a native's result of a
/// type parameter goes: in the word it returns, or to `out` for one of several words. An error
/// it raises comes back as its own, of several words in `err`.
///
/// # Safety
///
/// `f` is a live closure of one parameter whose result has the shape `r`, and `out` and `err`
/// are as the native's caller passes them.
unsafe fn lend(loc: u64, f: u64, p: u64, r: Shape, (out, err): (u64, u64)) -> Ret {
    let err = err as usize as *mut u64;
    // SAFETY: as the caller guarantees.
    unsafe {
        if r.words() > 1 {
            call1_out(loc, f, p, out as usize as *mut u64, err)
        } else {
            call1(loc, f, p, err)
        }
    }
}

/// `xs.with_ptr(f)`: `f` of the address of the list's first element (c.lending-buffer).
///
/// # Safety
///
/// `xs` is a live list of elements that C holds as `t` says, and the rest as for [`lend`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_prelude_List_with_ptr(
    loc: u64,
    t: u64,
    r: u64,
    xs: u64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees; the list lives until the call returns.
    unsafe {
        let (xs, t) = (xs as *mut Header, Layout(t));
        if t.in_place() {
            return lend(loc, f, list_address(xs), Shape(r), (out, err));
        }
        let mut copy = copied(xs, t);
        let p = copy_address(&mut copy);
        lend(loc, f, p, Shape(r), (out, err))
    }
}

/// `xs.with_mut_ptr(f)`: `f` of the address of the first element of the list the slot holds,
/// made unique first, so that what C writes there is the list's (c.lending-buffer). The list then
/// holds each element as `read` reads it, also when `f` raises or a handler ends the call, as
/// `lend` returns in both cases.
///
/// # Safety
///
/// `slot` holds a live list of elements that C holds as `t` says, and the rest as for [`lend`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_prelude_List_with_mut_ptr(
    loc: u64,
    t: u64,
    r: u64,
    slot: u64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees; the slot holds the list until the call returns.
    unsafe {
        let t = Layout(t);
        let xs = crate::object::unique_list(slot as usize as *mut u64);
        if t.in_place() {
            let ret = lend(loc, f, list_address(xs), Shape(r), (out, err));
            if t.is_bool() {
                truths(list::at(xs, 0), list::len(xs));
            }
            return ret;
        }
        let mut copy = copied(xs, t);
        let p = copy_address(&mut copy);
        let ret = lend(loc, f, p, Shape(r), (out, err));
        for i in 0..list::len(xs) {
            t.read(
                (p as usize as *const u8).add(i * t.size()),
                list::at(xs, i).cast(),
            );
        }
        ret
    }
}

/// Makes each of the `n` bytes at `at` the `bool` it is read as, 1 for any other than 0
/// (c.element-types).
///
/// # Safety
///
/// `at` points to `n` bytes of a unique list.
unsafe fn truths(at: *mut u8, n: usize) {
    // SAFETY: as the caller guarantees.
    for b in unsafe { std::slice::from_raw_parts_mut(at, n) } {
        *b = u8::from(*b != 0);
    }
}

/// `s.with_c_str(f)`: `f` of a copy of the string that a NUL ends, which lives until `f`
/// returns. A string that holds a NUL panics with `nul-in-string` (c.lending-buffer).
///
/// # Safety
///
/// `s` is a live string, and the rest as for [`lend`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_prelude_str_with_c_str(
    loc: u64,
    r: u64,
    s: u64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: the caller guarantees the string, and the closure and memory as for `lend`.
    unsafe {
        let bytes = text::bytes(&s);
        if let Some(at) = bytes.iter().position(|&b| b == 0) {
            let detail = format!("the string holds a NUL at byte {at}");
            crate::panic::panic(loc, crate::panic::NUL_IN_STRING, &detail);
        }
        let mut copy = Vec::with_capacity(bytes.len() + 1);
        copy.extend_from_slice(bytes);
        copy.push(0);
        lend(loc, f, copy.as_ptr() as u64, Shape(r), (out, err))
    }
}

/// `c.null()`: the address 0.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_std_c_null(_loc: u64, _t: u64) -> Ret {
    Ret::ok(0)
}

/// `p.is_null()`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_std_c_Ptr_is_null(_loc: u64, _t: u64, p: u64) -> Ret {
    Ret::ok(u64::from(p == 0))
}

/// `p.offset(n)`: the address `n` values of `T` further on, wrapping as a `u64` does.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_std_c_Ptr_offset(_loc: u64, t: u64, p: u64, n: u64) -> Ret {
    let size = Layout(t).size() as u64;
    Ret::ok(p.wrapping_add(n.wrapping_mul(size)))
}

/// `p.address()`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_std_c_Ptr_address(_loc: u64, _t: u64, p: u64) -> Ret {
    Ret::ok(p)
}

/// `p.read()`: the value of `T` at the address (c.element-types), whose words go to `out` when it
/// has several.
///
/// # Safety
///
/// The address holds a value that C holds as `t` says, and `out` points to room for its words.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_c_Ptr_read(_loc: u64, t: u64, p: u64, out: u64) -> Ret {
    let (t, at) = (Layout(t), p as usize as *const u8);
    let mut word = 0;
    // SAFETY: as the caller guarantees; a value of one word has room in `word`.
    unsafe {
        if t.words() == 1 {
            t.read(at, &raw mut word);
        } else {
            t.read(at, out as usize as *mut u64);
        }
    }
    Ret::ok(word)
}

/// `p.write(v)`: writes `v` at the address as C holds it, from its own word, or from its box when
/// it has several.
///
/// # Safety
///
/// The address has room for a value that C holds as `t` says, which C lets the program write, and
/// `v` is a live value.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_c_Ptr_write(_loc: u64, t: u64, p: u64, v: u64) -> Ret {
    let (t, at) = (Layout(t), p as usize as *mut u8);
    // SAFETY: as the caller guarantees; the box of a value holds its words one after another.
    unsafe {
        if t.words() == 1 {
            t.write(at, &raw const v);
        } else {
            t.write(at, data_field(v as usize as *mut Header, 0));
        }
    }
    Ret::unit()
}

/// `p.read_list(n)`: the `n` values of `T` from the address on, or `[]` when `n <= 0`.
///
/// # Safety
///
/// The address holds `n` values that C holds as `t` says.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_c_Ptr_read_list(
    _loc: u64,
    t: u64,
    p: u64,
    n: u64,
) -> Ret {
    let (t, at) = (Layout(t), p as usize as *const u8);
    let n = match n.cast_signed() {
        ..=0 => 0,
        n => usize::try_from(n).unwrap_or(usize::MAX),
    };
    let (shape, size) = (t.shape(), t.size());
    let all = bytes(n, size);
    bytes(n, shape.size());
    let xs = list::new(n, shape);
    // SAFETY: as the caller guarantees; the new list has room for `n` elements of the shape.
    unsafe {
        if t.in_place() {
            std::ptr::copy_nonoverlapping(at, list::at(xs, 0), all);
            if t.is_bool() {
                truths(list::at(xs, 0), n);
            }
        } else {
            for i in 0..n {
                t.read(at.add(i * size), list::at(xs, i).cast());
            }
        }
        list::set_len(xs, n);
    }
    Ret::ok(xs as u64)
}

/// `s.is_null()`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn stilt_std_c_Str_is_null(_loc: u64, s: u64) -> Ret {
    Ret::ok(u64::from(s == 0))
}

/// `s.to_str()`: the bytes up to the NUL, each maximal subpart of an invalid UTF-8 sequence
/// replaced by one U+FFFD (c.module-std-c).
///
/// # Safety
///
/// The address holds a string that a NUL ends.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_c_Str_to_str(_loc: u64, s: u64) -> Ret {
    // SAFETY: as the caller guarantees.
    let bytes = unsafe { std::ffi::CStr::from_ptr(s as usize as *const std::ffi::c_char) };
    Ret::ok(text::from(&String::from_utf8_lossy(bytes.to_bytes())))
}

/// Ends the program at a call of the C function `name`, which nothing that it runs with defines
/// (c.finding-functions and c.linked-functions).
///
/// # Safety
///
/// `name` is a live string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_rt_c_absent(name: u64) -> ! {
    // SAFETY: as the caller guarantees.
    let name = unsafe { text::text(&name) };
    crate::entry::fatal(&format!("no C function {name}"))
}

/// Ends the program at a call of the C function `name` with a type that WebAssembly doesn't give it
/// (c.linked-functions).
///
/// # Safety
///
/// `name` is a live string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_rt_c_other_types(name: u64) -> ! {
    // SAFETY: as the caller guarantees.
    let name = unsafe { text::text(&name) };
    crate::entry::fatal(&format!("the C function {name} has other types"))
}

pub(crate) fn symbols() -> Vec<(&'static str, *const u8)> {
    crate::exports![
        stilt_std_prelude_List_with_ptr,
        stilt_std_prelude_List_with_mut_ptr,
        stilt_std_prelude_str_with_c_str,
        stilt_std_c_null,
        stilt_std_c_Ptr_is_null,
        stilt_std_c_Ptr_offset,
        stilt_std_c_Ptr_address,
        stilt_std_c_Ptr_read,
        stilt_std_c_Ptr_write,
        stilt_std_c_Ptr_read_list,
        stilt_std_c_Str_is_null,
        stilt_std_c_Str_to_str,
        stilt_rt_c_absent,
        stilt_rt_c_other_types,
    ]
}
