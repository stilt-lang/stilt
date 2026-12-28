kind: fix

On Linux, `stilt test`, `stilt run` and `stilt check` no longer crash, very rarely, when a thread ends as soon as it starts, as one does for each short test: a bug of glibc could read the memory of a thread that had just ended.
