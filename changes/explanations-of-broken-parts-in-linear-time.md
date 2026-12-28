kind: fix

A long file with many syntax errors is read in time proportional to its length when its broken parts are longer than a few lines, or when each breaks at a form of another language, such as `use a::b` or `fn Area()`. The fix that renames a declaration to Stilt's case is offered once for each name, at its first declaration, and still renames every use.
