kind: fix

A stack overflow in the body of a handler that resumes now ends the program with `fatal: stack overflow` and status 134, as any other does, where a signal ended it with no message.
