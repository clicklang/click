# A signed shift of an unsigned parameter keeps its cast

`(x as int64) >> 4` copies the sign bit and `x >> 4` does not. The raised
subtraction dropped the cast from the shifted value, so it did not lower back
to the same term and verification stopped with an internal error.

```click
theorem difference(x: uint64, y: uint32) {
    requires x == 16u64;
    requires y == 5u32;
    ensures ((y as int64) - ((x as int64) >> (4 : int64)) : int64) < (127 : int64);
}

theorem weakened(x: uint64) {
    requires ((x as int64) >> (4 : int64)) < (60 : int64);
    ensures ((x as int64) >> (4 : int64)) < (61 : int64);
}
```

```expect
pass
```
