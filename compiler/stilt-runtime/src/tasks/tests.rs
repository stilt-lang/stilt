//! A task or a scope that the system gives no thread runs where it starts, as in the sequential
//! run (tasks.same-output-under-every-handler). The closures are written in Rust, with the code that
//! compiled closures have.

use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use super::{Here, here_or_root, reserve, running_jobs, set_here, threads, turn};
use crate::abi::Ret;
use crate::object::{alloc_data, data_field, drop, set_masks};
use crate::shape::Shape;
use crate::stacks::tests::REFUSED;
use crate::std_scope::{stilt_rt_scope_direct, stilt_std_task_Scope_spawn, stilt_std_task_scope};

/// How long a test waits for what never takes long.
const PATIENCE: Duration = Duration::from_secs(20);

/// Held by each test that uses the pool's threads, whose number is the process's.
static ALONE: Mutex<()> = Mutex::new(());

type Code0 = unsafe extern "C" fn(u64, u64, u64) -> Ret;
type Code1 = unsafe extern "C" fn(u64, u64, u64, u64) -> Ret;

const WORD: u64 = Shape::word(false).0;

/// A closure that captures nothing, whose code's slot is at `slot`.
fn closure(slot: u64) -> u64 {
    let object = alloc_data(1, 0);
    // SAFETY: the object has a field for the slot, a scalar.
    unsafe {
        *data_field(object, 0) = slot;
        set_masks(object, |_| 0);
    }
    object as u64
}

unsafe extern "C" fn raise_two(_: u64, _: u64, _: u64) -> Ret {
    Ret::raise(2)
}
static RAISE_TWO: Code0 = raise_two;

/// `|s| { try s.spawn(raise_two); io.read_line(); 0 }`, as far as its order goes: a thread runs it
/// past the task, up to a point that it can't take back, where it stops for good.
unsafe extern "C" fn start_one(loc: u64, _: u64, scope: u64, err: u64) -> Ret {
    let task = closure(&raw const RAISE_TWO as u64);
    stilt_rt_scope_direct();
    // SAFETY: the scope is the one that the native gave, and the closure is alive.
    let started = unsafe {
        let started = stilt_std_task_Scope_spawn(loc, WORD, WORD, scope, task, err);
        drop(task);
        started
    };
    if started.raised != 0 {
        return started;
    }
    turn();
    // SAFETY: the handle is the function's alone.
    unsafe { drop(started.value) };
    Ret::ok(0)
}
static START_ONE: Code1 = start_one;

/// What a scope of [`start_one`] raises under `task.threads()`, each thread refused if
/// `refused`. The scope runs on a thread of its own, since it may never end.
fn raised(refused: bool) -> Option<u64> {
    let (tell, told) = channel();
    std::thread::spawn(move || {
        REFUSED.set(refused);
        set_here(Some(Here {
            group: Some(Arc::default()),
            ..here_or_root()
        }));
        let f = closure(&raw const START_ONE as u64);
        // SAFETY: the closure is alive, and its value and its error take one word each.
        let ended = unsafe {
            let ended = stilt_std_task_scope(0, WORD, WORD, f, 0, 0);
            drop(f);
            ended
        };
        let _ = tell.send((ended.raised != 0).then_some(ended.value));
    });
    told.recv_timeout(PATIENCE).expect("the scope ends")
}

#[test]
fn a_scope_raises_what_its_first_task_does_with_or_without_threads() {
    let _alone = ALONE.lock().unwrap_or_else(PoisonError::into_inner);
    threads::idle().clear();
    assert_eq!(raised(false), Some(2));
    // The task's thread, once its job is over; the scope's function keeps its own.
    let since = Instant::now();
    while threads::idle().is_empty() {
        assert!(since.elapsed() < PATIENCE, "the task's thread is idle");
        std::thread::yield_now();
    }
    threads::idle().clear();
    assert_eq!(raised(true), Some(2));
}

#[test]
fn a_thread_that_gets_no_job_is_idle_again() {
    let _alone = ALONE.lock().unwrap_or_else(PoisonError::into_inner);
    let running = running_jobs();
    let thread = reserve().expect("a thread");
    assert_eq!(running_jobs(), running + 1);
    let idle = threads::idle().len();
    std::mem::drop(thread);
    assert_eq!((running_jobs(), threads::idle().len()), (running, idle + 1));
    threads::idle().clear();
    REFUSED.set(true);
    let refused = reserve();
    REFUSED.set(false);
    assert!(refused.is_none(), "the system refuses it");
    assert_eq!(running_jobs(), running);
}
