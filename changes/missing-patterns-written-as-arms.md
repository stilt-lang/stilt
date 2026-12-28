kind: fix

The pattern that E0329 says is missing can now be written as an arm as it stands. An anonymous record was named by its fields, as `x,y { x: false, y: false }`, and is now `{ x: false, y: false }`. A tuple of one element has its comma, as `(false,)`. A record of another module, whose name needs the module's before it, is written without a name, as `{ ok: false, .. }`.
