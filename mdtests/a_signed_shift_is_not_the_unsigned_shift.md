# A signed shift is not the unsigned shift

At `x = 18446744073709551615` the first is -1 and the second is 1.

```click
theorem same(x: uint64) {
    ensures ((x as int64) >> (63 : int64)) == ((x >> 63u64) as int64);
}
```

```expect
fail: could not establish `((x as int64) >> (63i64 : int64)) == ((x >> 63u64) as int64)`
```
