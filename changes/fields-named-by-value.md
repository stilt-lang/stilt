kind: fix

The field of a tuple is the one whose number the literal gives, however it is written: `t.1_0` and `t. 0xa` are field 10. The compiler reported that the tuple had no such field. `stilt fmt` formats a file with `t. 0xa`, which it refused.
