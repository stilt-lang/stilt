kind: fix

A trait that declares a method twice gives an error at the second one alone. Before, each call of the method was an error too, which said that the method was one of the trait and of the same trait.
