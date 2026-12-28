kind: language

What a module keeps private hides nothing from the modules that use it. If a dependency has a private function, method, constant, type or trait with the name of something you can use, your code now means what it can see: a field, a method of your own trait, a public item or a child module. E0213 is left for the names that mean nothing else. A macro's template may also name the private methods of its own module.
