kind: tools
rfc: 0005

`stilt migrate` rewrites a renamed method where a macro's template or quote writes it, once the package's uses of the macro say what it is called on. A call of a trait's method whose name the new edition gives to the library is written as `Trait.method(value, …)`, so it keeps its meaning. What `migrate` can't rewrite, it names with the reason.
