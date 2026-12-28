kind: fix

`stilt check --json` of a function with thousands of errors no longer takes minutes: each diagnostic formatted the whole function again to find its address.
