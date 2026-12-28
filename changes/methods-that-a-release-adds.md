kind: language
rfc: 0005

A method that a release adds to a type of `std` breaks no package. If a trait of yours already gives the type a method of that name, your impl is still accepted and your calls still name the trait's, until your package moves to the method's first edition.
