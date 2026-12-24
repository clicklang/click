# A displaced pointer distance needs bounds on the stated one

The stated distance can already be the largest `ptrdiff_t` holds, so adding
elements to it need not fit.

```click
theorem an_unbounded_displacement(p: int32*, e: int32*, n: int64) {
    requires defined(e - p);
    requires 0i64 <= n;
    requires n <= 100i64;
    ensures defined((e + n) - p) by { close(); }
}
```

```expect
fail: could not establish `defined((e + n - p))`
```
