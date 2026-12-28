//! The scopes of `std.net` (std.net-scopes): `with_connection`, `with_listener` and
//! `with_socket` open a handle as `connect`, `listen` and `socket` do, call their closure with
//! it `inout`, and close it however the call ends: when the closure returns, and when it
//! raises or a handler ends it, which reaches the native as a raise (handlers.call-that-handler-ends).
//! `Stream.closing` does the same with a connection that is already open, as one that `accept` gave.
//! A failure to open raises before the closure is called. Closing a handle that the closure
//! closed itself does nothing more.

use super::sockets::{self, Failure, Socket};
use crate::abi::{Ret, address, call1, call1_out};
use crate::shape::Shape;
use crate::text;

/// Opens a handle with `open`, then calls `f` with it and closes it.
///
/// # Safety
///
/// `host` is a live string; `f` is a live closure that takes a pointer to the handle's one word
/// and gives a value of the shape `t`, written to `out` when it has several words; `out` points
/// to room for those words, and `err` to room for an error's two words.
unsafe fn scoped(
    loc: u64,
    t: u64,
    (host, port): (u64, i64),
    open: fn(&str, i64) -> Result<i64, Failure>,
    (f, out, err): (u64, u64, u64),
) -> Ret {
    // SAFETY: the caller guarantees the string, which outlives the call.
    match open(unsafe { text::text(&host) }, port) {
        // SAFETY: as the caller guarantees.
        Ok(id) => unsafe { closing(loc, t, id, (f, out, err)) },
        // SAFETY: the caller guarantees the room.
        Err(failure) => unsafe { super::raise(failure, err) },
    }
}

/// Calls `f` with the handle `id`, and closes it when the call ends, whatever `f` made of its own.
///
/// # Safety
///
/// As for [`scoped`], but that `err` is as the native's caller passes it: room for the words of
/// an error of several, when `f` can raise one.
unsafe fn closing(loc: u64, t: u64, id: i64, (f, out, err): (u64, u64, u64)) -> Ret {
    // A `Stream`, `Listener` or `Socket` is a record of one field, the handle's number, held
    // in one word.
    let mut handle = id as u64;
    let at = address(&raw mut handle);
    let err_at = err as usize as *mut u64;
    // SAFETY: as the caller guarantees of `f`, `out` and `err`.
    let ended = unsafe {
        if Shape(t).words() > 1 {
            call1_out(loc, f, at, out as usize as *mut u64, err_at)
        } else {
            call1(loc, f, at, err_at)
        }
    };
    sockets::with(id, Socket::close);
    ended
}

/// `with_connection(host, port, f)`: a connection, as `connect` opens it, for the call of `f`.
///
/// # Safety
///
/// As for [`scoped`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_net_with_connection(
    loc: u64,
    t: u64,
    host: u64,
    port: i64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees.
    unsafe { scoped(loc, t, (host, port), sockets::connect, (f, out, err)) }
}

/// `with_listener(host, port, f)`: a listener, as `listen` binds it, for the call of `f`.
///
/// # Safety
///
/// As for [`scoped`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_net_with_listener(
    loc: u64,
    t: u64,
    host: u64,
    port: i64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees.
    unsafe { scoped(loc, t, (host, port), sockets::listen, (f, out, err)) }
}

/// `with_socket(host, port, f)`: a UDP socket, as `socket` binds it, for the call of `f`.
///
/// # Safety
///
/// As for [`scoped`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_net_with_socket(
    loc: u64,
    t: u64,
    host: u64,
    port: i64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees.
    unsafe { scoped(loc, t, (host, port), sockets::datagrams, (f, out, err)) }
}

/// `scope(id, f)`, which is `Stream.closing`: a connection that is already open, for the call of
/// `f`. It raises what `f` raises alone.
///
/// # Safety
///
/// As for [`closing`].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn stilt_std_net_scope(
    loc: u64,
    t: u64,
    id: i64,
    f: u64,
    out: u64,
    err: u64,
) -> Ret {
    // SAFETY: as the caller guarantees.
    unsafe { closing(loc, t, id, (f, out, err)) }
}

/// The functions of this module that compiled code calls, by name.
pub(crate) fn symbols() -> Vec<(&'static str, *const u8)> {
    crate::exports![
        stilt_std_net_with_connection,
        stilt_std_net_with_listener,
        stilt_std_net_with_socket,
        stilt_std_net_scope,
    ]
}
