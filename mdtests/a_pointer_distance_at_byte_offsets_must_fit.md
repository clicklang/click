# A pointer distance at byte offsets must fit

The offsets are bytes and the elements are `int32`. That the distance is a
whole number of elements does not say that it fits `ptrdiff_t`.

```click
theorem far_apart(p: uint8*, k: int64, j: int64) {
    requires p != 0;
    requires k == 8000000000000000000i64;
    requires j == -8000000000000000000i64;
    requires (((address(p + k) - address(p + j)) as uint64) as int64) % 4i64 == 0i64;
    ensures defined(((p + k) as (int32 *)) - ((p + j) as (int32 *))) by { close(); }
}
```

```expect
fail: could not establish `defined(
```
