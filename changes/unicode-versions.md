kind: language
rfc: 0006

The tables of `std.text` can move to a later version of Unicode in a January release, for the packages of every edition, and no other release changes them. Such a release's notes name both versions and list the characters whose results change. This release keeps Unicode 17.0.0. If you store data made from the tables, such as keys folded by `text.lower`, store `text.unicode_version()` beside it and make the data again when the two differ.
