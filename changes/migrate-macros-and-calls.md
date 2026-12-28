kind: tools
rfc: 0005

`stilt migrate` rewrites a renamed method where a macro's template or quote writes it, once the package's uses of the macro say what it is called on. A call of a trait's method whose name the new edition gives to the library is written as `Trait.method(value, …)`, so it keeps its meaning, and a key path that holds one becomes a closure. Where no rewrite would keep a call's meaning, `migrate` writes nothing, names the call with the reason, and exits with status 1. A name that it leaves without that risk, it names with the reason too.
