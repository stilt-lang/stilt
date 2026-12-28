kind: fix

Under `task.threads()`, a program no longer hangs when the system refuses a thread for a scope: the scope runs where it starts, as under `task.sequential()`, and gives the same result.
