//! The memory that the process's allocator holds free, which only a process that goes on for long
//! after it freed much has a use for giving back: the compiler's engine (goal bounded-cache).

/// Gives the pages that the allocator holds free back to the system. glibc keeps an arena for each
/// thread that allocates, and by itself gives back only the end of one, so an engine that has
/// built a program with many threads would stay as large as it ever was. The other allocators do
/// it by themselves.
pub fn give_back() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: `malloc_trim` takes any padding, and locks each arena while it reads it, so that any
    // thread may call it at any time.
    unsafe {
        libc::malloc_trim(0);
    }
}
