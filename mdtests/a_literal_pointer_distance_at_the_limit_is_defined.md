# A literal pointer distance at the limit is defined

The pointers are 2^63 - 1 bytes apart one way and -2^63 the other, the two ends
of `ptrdiff_t`.

```click
theorem at_the_limits(p: uint8*) {
    requires p != 0;
    ensures defined((p + 5000000000000000000i64) - (p + (-4223372036854775807i64))) by { close(); }
    ensures defined((p + (-5000000000000000000i64)) - (p + 4223372036854775808i64)) by { close(); }
}
```

```expect
pass
```
