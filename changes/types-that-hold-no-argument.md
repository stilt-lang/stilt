kind: fix

A property takes a type that writes itself at larger arguments only where nothing holds them, as `type Tagged<T> = | Plain | Marked(Tag<Tagged<List<T>>>)` does with `type Tag<T> = | Tag`. It holds two types, so its values can be generated.
