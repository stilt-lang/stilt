kind: fix

A closure that names a tuple of a pack only inside a spread compiles. With `xs: (..Ts)`, the closure `|| [..{ let _ = xs; 1 }].len()` stopped stilt on an internal error when `xs` had two elements or more. This corrects a fault, against the paragraph `variadics.spread-expressions`.
