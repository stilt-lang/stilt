//! The threads that tasks run on: a pool of threads with the program's stack (`crate::entry`),
//! so that a stack overflow in a task ends the program with status 134 as in `main`, each kept
//! once its job ends for the next, up to [`KEPT`] idle ones. A thread is started for a job when
//! none is idle, so a task that waits for another never waits for a thread. A caller takes the
//! thread before it makes the job ([`reserve`]): past [`MOST`] running jobs, or when the system
//! starts no more threads, it gets none, and runs the code itself as the sequential run does. A
//! job never runs on the thread that made it, since a job that stops for good keeps its thread
//! (`crate::tasks::abandon`), and those that wait for it would stop with it.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Mutex, MutexGuard, PoisonError};

use crate::entry::enter;

/// A job: the code a thread runs.
pub(crate) type Job = Box<dyn FnOnce() + Send>;

/// The most idle threads kept.
const KEPT: usize = 16;

/// The most jobs running at once.
const MOST: usize = 512;

/// The idle threads, each by the channel it takes its next job from.
static IDLE: Mutex<Vec<Sender<Job>>> = Mutex::new(Vec::new());

/// The jobs running, and the threads taken for one.
static RUNNING: AtomicUsize = AtomicUsize::new(0);

/// How many jobs run on the pool's threads, or are about to.
pub(crate) fn running() -> usize {
    RUNNING.load(Ordering::Acquire)
}

/// A thread of the pool, taken for one job, which it waits for: the channel it takes it from.
/// One that is let go of without a job is idle again.
#[derive(Debug)]
pub(crate) struct Thread(Option<Sender<Job>>);

/// Takes a thread of the pool for a job, an idle one or a new one, or none when [`MOST`] jobs run
/// or the system starts no thread.
pub(crate) fn reserve() -> Option<Thread> {
    let mut taken = None;
    if RUNNING.fetch_add(1, Ordering::AcqRel) < MOST {
        taken = idle().pop();
        // The idle ones are let go of first: a thread takes a while to start.
        taken = taken.or_else(started);
    }
    if taken.is_none() {
        RUNNING.fetch_sub(1, Ordering::AcqRel);
        return None;
    }
    Some(Thread(taken))
}

/// The idle threads, held.
pub(super) fn idle() -> MutexGuard<'static, Vec<Sender<Job>>> {
    IDLE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A new thread of the pool, unless the system starts none.
fn started() -> Option<Sender<Job>> {
    let (tx, rx) = channel();
    let theirs = tx.clone();
    crate::stacks::detached("task", move || work(&theirs, &rx)).ok()?;
    Some(tx)
}

impl Thread {
    /// Runs `job` on the thread.
    pub(crate) fn start(mut self, job: Job) {
        let sent = self.0.take().map(|thread| thread.send(job));
        // A thread that ends is neither idle nor taken, so this one waits.
        assert!(matches!(sent, Some(Ok(()))), "a thread waits for its job");
    }
}

impl Drop for Thread {
    fn drop(&mut self) {
        if let Some(thread) = self.0.take() {
            RUNNING.fetch_sub(1, Ordering::AcqRel);
            idle().push(thread);
        }
    }
}

/// A thread of the pool: runs each job that it is given, idle between two.
fn work(tx: &Sender<Job>, rx: &Receiver<Job>) {
    enter();
    while let Ok(job) = rx.recv() {
        job();
        RUNNING.fetch_sub(1, Ordering::AcqRel);
        let mut idle = idle();
        if idle.len() >= KEPT {
            return;
        }
        idle.push(tx.clone());
    }
}
