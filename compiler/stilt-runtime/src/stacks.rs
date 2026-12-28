//! The threads that run a program's code, and their stacks. Each asks for 1 GiB, enough for a
//! recursion millions of calls deep, which the system reserves and gives memory only as calls
//! reach it, so a thread that never goes deep costs no more than with a small stack. A system
//! that counts what it reserves against a limit, as Linux does with strict overcommit, may refuse
//! that much, and the thread then gets the largest of the smaller stacks that it grants, so the
//! program starts and only its deepest recursions end with a stack overflow.

use std::io;
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::{Builder, JoinHandle};

/// The size of the stack that each thread that runs the program's code asks for first.
pub(crate) const STACK: usize = 1024 * 1024 * 1024;

/// The sizes asked for in turn, the last above the stack that program.recursion-depth needs.
const SIZES: [usize; 3] = [STACK, 256 * 1024 * 1024, 16 * 1024 * 1024];

/// Starts a thread named `name` that runs `f`, on the largest stack of [`SIZES`] that the system
/// grants, or gives the error of the smallest.
pub(crate) fn spawn<F, T>(name: &str, f: F) -> io::Result<JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    #[cfg(test)]
    if tests::REFUSED.get() {
        return Err(io::ErrorKind::WouldBlock.into());
    }
    // A refused thread drops what it was given, so it gets `f` through a slot that only the
    // thread that starts empties.
    let slot = Arc::new(Mutex::new(Some(f)));
    let mut refused = None;
    for size in SIZES {
        let theirs = Arc::clone(&slot);
        let started = Builder::new()
            .name(name.to_owned())
            .stack_size(size)
            .spawn(move || {
                let f = theirs
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .take()
                    .expect("only the thread that starts takes the function");
                f()
            });
        match started {
            Ok(handle) => return Ok(handle),
            Err(error) => refused = Some(error),
        }
    }
    Err(refused.expect("SIZES isn't empty"))
}

/// Starts a thread as [`spawn`] does, which nobody joins. It waits to run `f` until its handle is
/// gone, so that it can't end while the handle goes: glibc's `pthread_detach` reads the thread
/// after the moment from which an ending thread frees itself (its bug 19951), and frees at once a
/// stack as large as [`STACK`], so the read could end the process. A thread that the system refuses
/// leaves nothing that waits.
pub(crate) fn detached(name: &str, f: impl FnOnce() + Send + 'static) -> io::Result<()> {
    let gate = Arc::new(Mutex::new(()));
    let shut = gate.lock().unwrap_or_else(PoisonError::into_inner);
    let theirs = Arc::clone(&gate);
    let handle = spawn(name, move || {
        drop(theirs.lock());
        f();
    })?;
    drop(handle);
    drop(shut);
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use std::cell::Cell;

    thread_local! {
        /// Whether the system refuses the threads that the current thread asks for, as when the
        /// user has no more left.
        pub(crate) static REFUSED: Cell<bool> = const { Cell::new(false) };
    }

    #[test]
    fn a_thread_runs_its_function_once() {
        let handle = super::spawn("test", || 6 * 7).expect("a thread");
        assert_eq!(handle.join().ok(), Some(42));
    }

    /// Whether the current thread's handle is gone, so that nobody can join it. musl gives no
    /// answer: it joins a thread that is detached twice.
    #[cfg(any(target_os = "macos", target_env = "gnu"))]
    fn handle_gone() -> bool {
        // SAFETY: the thread is the current one, so it is alive.
        unsafe { libc::pthread_detach(libc::pthread_self()) == libc::EINVAL }
    }

    /// Many threads start others at once, so that one is often held up between the start of a
    /// thread and the end of its handle.
    #[cfg(any(target_os = "macos", target_env = "gnu"))]
    #[test]
    fn a_thread_that_nobody_joins_runs_once_its_handle_is_gone() {
        let start = || {
            let (tell, told) = std::sync::mpsc::channel();
            for _ in 0..200 {
                let tell = tell.clone();
                super::detached("test", move || {
                    tell.send(handle_gone()).expect("the test waits");
                })
                .expect("a thread");
                assert!(
                    told.recv().expect("the thread runs"),
                    "a thread with a handle"
                );
            }
        };
        std::thread::scope(|scope| {
            let starters: Vec<_> = (0..16).map(|_| scope.spawn(start)).collect();
            for starter in starters {
                starter.join().expect("each thread runs without its handle");
            }
        });
    }

    #[test]
    fn a_thread_that_the_system_refuses_leaves_nothing_waiting() {
        let held = std::sync::Arc::new(());
        let theirs = std::sync::Arc::clone(&held);
        REFUSED.set(true);
        let started = super::detached("test", move || drop(theirs));
        REFUSED.set(false);
        assert!(started.is_err());
        assert_eq!(
            std::sync::Arc::strong_count(&held),
            1,
            "its function is gone"
        );
    }
}
