# A pointer distance within one object must fit in bytes

C11 6.5.6p9 defines a subtraction of `int32*` pointers only within one array,
whose bytes a `ptrdiff_t` counts. Here the 4 * 10^18 elements between the
pointers fit, and their 1.6 * 10^19 bytes do not.

```click
theorem far_apart(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires a == 2000000000000000000i64;
    requires b == -2000000000000000000i64;
    ensures defined((p + a) - (p + b)) by { close(); }
}
```

```expect
fail: their distance in bytes must be from -9223372036854775808 to 9223372036854775807
```
