kind: tools

When a bug in `stilt`, or C code that a program calls, makes a process read or write memory that it may not, the process now says so on stderr before the signal ends it, with the address, and `stilt test` says which test ran. A command whose engine died says so too, with the fault that the engine's log tells of, before it runs without the engine.
