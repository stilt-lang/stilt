kind: tools

A version's number now covers every change that can give your code another meaning. A version needs a new major number when it adds a type beside a constant of its name, or a method with the name of a field that holds a function. It needs one when it adds a constant to a trait, or when its own code uses a capability that it didn't use. A new trait with its methods needs only a new minor number, and private traits and their impls need none. A release checks each version by the rules it knows, so one that an earlier release accepted can be E0604 or E0605.
