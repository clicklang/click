# A widened negative byte read as int64 is not its uint64 value

Both sides start from one cast to `uint64`. Read as `int64` it is `a`, and as
`uint64` it is `a + 2^64`.

```click
theorem one_reading(a: int8) {
    requires a < 0 as int8;
    ensures to_integer(((a as uint64) as int64) + 1i64) == to_integer(a as uint64) + 1;
}
```

```expect
fail: `close()` failed
```
