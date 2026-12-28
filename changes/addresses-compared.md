kind: fix

Comparing, sorting or printing a `c.Ptr`, or using one as a map's key, works by its address instead of ending the program with a segmentation fault. `==` on a `c.Str`, which gave `false` even for a value and itself, compares addresses too. Compare the texts of two `c.Str`s with `to_str`.
