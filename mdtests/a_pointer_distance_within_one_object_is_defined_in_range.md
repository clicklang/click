# A pointer distance within one object is defined in range

The controls for `a_pointer_distance_within_one_object_must_fit_in_bytes.md`
and `a_pointer_distance_at_byte_offsets_must_fit.md`.

```click
theorem signed_offsets(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires 0i64 <= a and a <= 1000i64;
    requires -1000i64 <= b and b <= 0i64;
    ensures defined((p + a) - (p + b)) by { close(); }
}

theorem the_last_distance_up(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires a == 1152921504606846976i64 and b == -1152921504606846975i64;
    ensures defined((p + a) - (p + b)) by { close(); }
}

theorem the_last_distance_down(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires a == -1152921504606846976i64 and b == 1152921504606846976i64;
    ensures defined((p + a) - (p + b)) by { close(); }
}

theorem unsigned_offset(p: int32*, n: uint64) {
    requires p != 0;
    requires n <= 2305843009213693951u64;
    ensures defined((p + n) - p) by { close(); }
}

theorem unsigned_offsets(p: int32*, n: uint64, m: uint64) {
    requires p != 0;
    requires n <= m and m <= 1000u64;
    ensures defined((p + m) - (p + n)) by { close(); }
    ensures defined((p + n + 1) - (p + 1)) by { close(); }
}

theorem narrow_offsets(p: int32*, i: int32, j: int32) {
    requires p != 0;
    ensures defined((p + i) - (p + j)) by { close(); }
}

theorem byte_offsets(p: uint8*, k: int64, j: int64) {
    requires p != 0;
    requires 0i64 <= k and k <= 1000i64;
    requires -1000i64 <= j and j <= 0i64;
    requires (((address(p + k) - address(p + j)) as uint64) as int64) % 4i64 == 0i64;
    ensures defined(((p + k) as (int32 *)) - ((p + j) as (int32 *))) by { close(); }
}
```

```expect
pass
```
