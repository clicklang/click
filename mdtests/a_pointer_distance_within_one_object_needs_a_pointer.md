# The distance of two offsets from a pointer needs the pointer not null

Bounded offsets are not enough: a null `p` points into no array, so the refusal
names the missing `p != 0`.

```click
theorem bounded_offsets(p: int32*, i: uint64, end: uint64) {
    requires i <= end and end <= 2305843009213693951u64;
    ensures defined((p + end) - (p + i)) by { close(); }
}
```

```expect
fail: the available facts do not show `p != 0`
```
