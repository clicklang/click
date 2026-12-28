# A defined pointer distance is a whole number of elements

`defined(e - p)` states C's whole precondition for the subtraction (C11
6.5.6p9), so its bytes divide by the element width, and later statements may
subtract the pair without another premise.

```click
theorem a_defined_distance_is_whole(p: int32*, e: int32*) {
    requires defined(e - p);
    ensures (((address(e) - address(p)) as uint64) as int64) % 4i64 == 0i64 by { close(); }
}

theorem a_displaced_distance_is_defined(p: int32*, e: int32*, n: int64) {
    requires defined(e - p);
    requires 0i64 <= n and n <= 100i64;
    requires 0i64 <= (e - p) and (e - p) <= 1000i64;
    ensures defined((e + n) - p) by { close(); }
}
```

```expect
pass
```
