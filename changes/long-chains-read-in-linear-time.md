kind: fix

A long chain of method calls is parsed and formatted in time proportional to its length: `stilt fmt` took 11 s on a generated chain of 16,000 calls.
