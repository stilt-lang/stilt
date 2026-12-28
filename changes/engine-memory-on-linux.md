kind: fix

On Linux, the engine gives the memory that a build no longer needs back to the system, once it has answered. On a project of 100,000 lines, its process stayed as large as it was during the build, over 1 GB on some machines.
