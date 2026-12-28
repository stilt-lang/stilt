kind: fix

`stilt fmt` no longer moves the lines of a macro use's group further left each time it runs, when the group opens on a line inside an earlier group of the same use, as the `{` of `same!(a` and `    + b){`. What it wrote that didn't move is unchanged.
