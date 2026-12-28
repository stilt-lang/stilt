//! Threads that nobody joins. Each waits to run its work until its handle is gone, so that it can't
//! end while the handle goes: glibc's `pthread_detach` reads the thread after the moment from which
//! an ending thread frees itself (its bug 19951), and the read ends the process when the thread's
//! stack is no longer mapped, as a large one isn't. The runtime has its own
//! (`stilt_runtime::stacks`), since it depends on no crate of the compiler.

use std::io;
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::{Builder, Scope};

/// Starts a thread that runs `work`, or gives the system's error, `work` gone.
///
/// # Errors
///
/// When the system starts no thread.
pub fn detached(work: impl FnOnce() + Send + 'static) -> io::Result<()> {
    gated(work, |work| Builder::new().spawn(work))
}

/// Starts the thread of `scope` that `builder` describes, which runs `work`: the scope waits for
/// the work, and nobody for the thread.
///
/// # Errors
///
/// When the system starts no thread.
pub fn unjoined<'scope>(
    builder: Builder,
    scope: &'scope Scope<'scope, '_>,
    work: impl FnOnce() + Send + 'scope,
) -> io::Result<()> {
    gated(work, |work| builder.spawn_scoped(scope, work))
}

/// Starts a thread by `start`, which gives its handle, and lets it run `work` once the handle is
/// gone. A thread that doesn't start leaves nothing that waits.
fn gated<'a, H>(
    work: impl FnOnce() + Send + 'a,
    start: impl FnOnce(Box<dyn FnOnce() + Send + 'a>) -> io::Result<H>,
) -> io::Result<()> {
    let gate = Arc::new(Mutex::new(()));
    let shut = gate.lock().unwrap_or_else(PoisonError::into_inner);
    let theirs = Arc::clone(&gate);
    let handle = start(Box::new(move || {
        drop(theirs.lock());
        work();
    }))?;
    drop(handle);
    drop(shut);
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::mpsc::channel;
    use std::thread::Builder;

    /// A thread's handle, which takes a while to go.
    struct Handle(Arc<AtomicBool>);

    impl Drop for Handle {
        fn drop(&mut self) {
            std::thread::sleep(std::time::Duration::from_millis(50));
            self.0.store(true, Ordering::SeqCst);
        }
    }

    #[test]
    fn a_thread_runs_its_work_once_its_handle_is_gone() {
        let gone = Arc::new(AtomicBool::new(false));
        let seen = Arc::clone(&gone);
        let (tell, told) = channel();
        let work = move || {
            let seen = seen.load(Ordering::SeqCst);
            tell.send(seen).expect("the test waits");
        };
        super::gated(work, |work| {
            Builder::new().spawn(work)?;
            Ok(Handle(gone))
        })
        .expect("a thread");
        assert_eq!(told.recv(), Ok(true));
    }

    #[test]
    fn a_thread_that_does_not_start_leaves_nothing_waiting() {
        let held = Arc::new(());
        let theirs = Arc::clone(&held);
        let started = super::gated(
            move || drop(theirs),
            |_| Err::<(), _>(io::ErrorKind::WouldBlock.into()),
        );
        assert!(started.is_err());
        assert_eq!(Arc::strong_count(&held), 1, "its work is gone");
    }

    #[test]
    fn a_scope_waits_for_the_work_of_a_thread_that_nobody_joins() {
        let runs = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                super::unjoined(Builder::new(), scope, || {
                    runs.fetch_add(1, Ordering::SeqCst);
                })
                .expect("a thread");
            }
        });
        assert_eq!(runs.load(Ordering::SeqCst), 8);
    }
}
