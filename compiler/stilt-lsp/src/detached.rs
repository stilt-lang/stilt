//! Threads that nobody joins. The crate depends on no other of the compiler, so it has its own
//! `detached`, as `stilt_db::parallel` has.

use std::io;
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::Builder;

/// Starts a thread that runs `work` once its handle is gone, so that it can't end while the handle
/// goes: glibc's `pthread_detach` reads the thread after the moment from which an ending thread
/// frees itself (its bug 19951).
pub(crate) fn detached(work: impl FnOnce() + Send + 'static) -> io::Result<()> {
    let gate = Arc::new(Mutex::new(()));
    let shut = gate.lock().unwrap_or_else(PoisonError::into_inner);
    let theirs = Arc::clone(&gate);
    let handle = Builder::new().spawn(move || {
        drop(theirs.lock());
        work();
    })?;
    drop(handle);
    drop(shut);
    Ok(())
}
