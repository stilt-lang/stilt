//! The faults of a process that runs compiled code (program.exit-statuses). Running past the end
//! of a stack, a thread's ([`crate::stacks`]) or that of a handler's body (`crate::fiber`), faults
//! on its guard: the handler here reports a stack overflow, and ends the process with status 134.
//! Any other fault is a bug of the toolchain, or of C code that the program calls. The process
//! then dies of the signal, as it would with no handler, so that the system can keep its memory for
//! a debugger, but it first says on stderr what happened, and what the process was doing if it
//! said so ([`doing`]): a process that a signal ends says nothing by itself.
//!
//! The handler runs on a stack of its own, since the one that overflowed has no room, and calls
//! only functions that are safe in a signal's handler, so it formats its report by hand.

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};

use crate::stacks::STACK;

/// The stack the handler of a thread runs on, which the thread keeps until it ends, when it
/// unregisters the stack and gives back its memory.
struct AlternateStack(#[expect(dead_code, reason = "the memory the kernel uses")] Box<[u8]>);

impl Drop for AlternateStack {
    fn drop(&mut self) {
        let off = libc::stack_t {
            ss_sp: std::ptr::null_mut(),
            ss_flags: libc::SS_DISABLE,
            ss_size: 0,
        };
        // SAFETY: disabling a thread's alternate stack has no preconditions.
        unsafe { libc::sigaltstack(&raw const off, std::ptr::null_mut()) };
    }
}

thread_local! {
    static ALTERNATE: RefCell<Option<AlternateStack>> = const { RefCell::new(None) };
    /// The highest address of the current thread's stack, which the handler compares with, set
    /// before the thread runs compiled code, so that the handler reads it without making it.
    static STACK_TOP: Cell<usize> = const { Cell::new(0) };
}

/// Starts catching the faults of the current thread, which is about to run compiled code, its
/// stack's top being near this call.
pub(crate) fn enter() {
    let top = 0u8;
    STACK_TOP.set(std::ptr::from_ref(&top) as usize);
    install_alternate_stack();
}

/// Gives the thread a stack for the handler, which can't run on the stack that overflowed. A
/// thread that has one keeps it: dropping the first for a second would unregister the second.
fn install_alternate_stack() {
    const SIZE: usize = 64 * 1024;
    if ALTERNATE.with_borrow(Option::is_some) {
        return;
    }
    let mut memory = vec![0u8; SIZE].into_boxed_slice();
    let stack = libc::stack_t {
        ss_sp: memory.as_mut_ptr().cast(),
        ss_flags: 0,
        ss_size: SIZE,
    };
    // SAFETY: `stack` describes memory that the thread keeps until it ends, when it
    // unregisters the stack before giving the memory back.
    unsafe { libc::sigaltstack(&raw const stack, std::ptr::null_mut()) };
    ALTERNATE.with_borrow_mut(|alternate| *alternate = Some(AlternateStack(memory)));
}

/// The signals of a fault, with what each is called.
const SIGNALS: [(libc::c_int, &str); 2] = [
    (libc::SIGSEGV, "segmentation fault"),
    (libc::SIGBUS, "bus error"),
];

/// The handler that each of [`SIGNALS`] had before [`catch`], which takes a fault first when
/// it isn't an overflow that this one knows: Rust's own reports the overflow of the stack of a
/// thread that runs none of the program's code, as those that compile it do.
static EARLIER: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

/// Installs the handler of the faults, unless it is installed. A compiler does as it starts, so
/// that its own faults are reported too, and a program as it is prepared.
pub fn catch() {
    for ((signal, _), earlier) in SIGNALS.iter().zip(&EARLIER) {
        // SAFETY: the handler only calls async-signal-safe functions, and the actions are set up
        // as `sigaction` requires.
        unsafe {
            let mut old: libc::sigaction = std::mem::zeroed();
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = on_fault as *const () as usize;
            action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            libc::sigemptyset(&raw mut action.sa_mask);
            libc::sigaction(*signal, &raw const action, &raw mut old);
            let handler = old.sa_flags & libc::SA_SIGINFO != 0
                && ![action.sa_sigaction, libc::SIG_DFL, libc::SIG_IGN].contains(&old.sa_sigaction);
            if handler {
                earlier.store(old.sa_sigaction, Ordering::Release);
            }
        }
    }
}

/// The most bytes of what the process is doing that a report shows.
const SHOWN: usize = 240;

/// What the process is doing, as [`doing`] said last, and its length, in atomics, so that the
/// handler can read them whatever the fault interrupted.
static DOING: [AtomicU8; SHOWN] = [const { AtomicU8::new(0) }; SHOWN];
static LENGTH: AtomicUsize = AtomicUsize::new(0);

/// Says what the process does from now on, such as "running the test `sums`", for the report of a
/// fault: no other sign of it is left when a signal ends the process.
pub fn doing(what: &str) {
    let what = &what.as_bytes()[..what.floor_char_boundary(SHOWN)];
    LENGTH.store(0, Ordering::Release);
    for (to, &from) in DOING.iter().zip(what) {
        to.store(from, Ordering::Relaxed);
    }
    LENGTH.store(what.len(), Ordering::Release);
}

/// Whether a fault at `address` is a stack overflow on the current thread: in the guard below
/// its stack, or below that of a handler's body.
fn overflow(address: usize) -> bool {
    let top = STACK_TOP.with(Cell::get);
    let guard = 16 * 1024 * 1024;
    address < top && address + STACK + guard >= top || crate::effects::overflowed(address)
}

extern "C" fn on_fault(
    signal: libc::c_int,
    info: *mut libc::siginfo_t,
    context: *mut libc::c_void,
) {
    // SAFETY: the kernel passes a valid `siginfo_t` to a handler installed with `SA_SIGINFO`.
    let (address, code) = unsafe { ((*info).si_addr() as usize, (*info).si_code) };
    if overflow(address) {
        // A task's report waits for its turn, as a panic does.
        crate::tasks::fault_turn();
        end_line();
        write(b"fatal: stack overflow\n");
        // SAFETY: `_exit` is async-signal-safe, and `status` loads an atomic.
        unsafe { libc::_exit(crate::entry::status(134)) };
    }
    let kind = SIGNALS.iter().position(|&(s, _)| s == signal).unwrap_or(0);
    let earlier = EARLIER[kind].load(Ordering::Acquire);
    if earlier != 0 {
        // SAFETY: `catch` keeps only a handler that was installed with `SA_SIGINFO`, which takes
        // these arguments; Rust's own ends the process, or returns for the signal to end it.
        unsafe {
            let earlier: extern "C" fn(libc::c_int, *mut libc::siginfo_t, *mut libc::c_void) =
                std::mem::transmute(earlier);
            earlier(signal, info, context);
        }
    }
    report(SIGNALS[kind].1, address, code);
    // SAFETY: restoring the default action and raising the signal again are async-signal-safe.
    // The signal, held back while its handler runs, ends the process as the handler returns, at
    // the instruction that faulted.
    unsafe {
        libc::signal(signal, libc::SIG_DFL);
        libc::raise(signal);
    }
}

/// Writes that a fault of this name happened at `address`, with the system's code for its cause,
/// and what the process was doing.
fn report(name: &str, address: usize, code: libc::c_int) {
    let mut line = Line::new();
    line.push(b"fatal: ");
    line.push(name.as_bytes());
    line.push(b" at address 0x");
    line.number(address, 16);
    line.push(b" (code ");
    line.number(usize::try_from(code).unwrap_or(0), 10);
    line.push(b")");
    let length = LENGTH.load(Ordering::Acquire).min(SHOWN);
    if length > 0 {
        line.push(b" while ");
        for byte in &DOING[..length] {
            line.push(&[byte.load(Ordering::Relaxed)]);
        }
    }
    line.push(b"\n");
    end_line();
    write(line.written());
}

/// Ends the line that the program left open on standard error, if it did.
fn end_line() {
    if crate::io::take_open_line() {
        write(b"\n");
    }
}

/// A line made without allocating, which drops what it has no room for.
struct Line {
    bytes: [u8; SHOWN + 128],
    length: usize,
}

impl Line {
    fn new() -> Self {
        Self {
            bytes: [0; SHOWN + 128],
            length: 0,
        }
    }

    fn push(&mut self, more: &[u8]) {
        for (to, &from) in self.bytes[self.length..].iter_mut().zip(more) {
            *to = from;
            self.length += 1;
        }
    }

    /// Adds `n` in this base, of at most 16.
    fn number(&mut self, mut n: usize, base: usize) {
        let mut digits = [0u8; 20];
        let mut at = digits.len();
        while at == digits.len() || n > 0 {
            at -= 1;
            digits[at] = b"0123456789abcdef"[n % base];
            n /= base;
        }
        self.push(&digits[at..]);
    }

    fn written(&self) -> &[u8] {
        &self.bytes[..self.length]
    }
}

/// Writes `message` to standard error, which a signal's handler may do.
fn write(message: &[u8]) {
    // SAFETY: `write` is async-signal-safe, and the bytes are initialized.
    unsafe { libc::write(2, message.as_ptr().cast(), message.len()) };
}

#[cfg(test)]
mod tests {
    use super::Line;

    #[test]
    fn a_line_shows_numbers_and_drops_what_it_has_no_room_for() {
        let mut line = Line::new();
        line.number(0, 16);
        line.push(b" ");
        line.number(0xdead_beef, 16);
        line.push(b" ");
        line.number(usize::MAX, 10);
        assert_eq!(line.written(), b"0 deadbeef 18446744073709551615");
        line.push(&[b'x'; 1000]);
        assert_eq!(line.written().len(), line.bytes.len());
    }
}
