# A defined pointer distance has a direction

A distance of -2^63 fits `ptrdiff_t` and its opposite does not, so
`defined(q - p)` does not give `defined(p - q)`.

```click
theorem flip(p: uint8*, q: uint8*) {
    requires defined(q - p);
    ensures defined(p - q) by { close(); }
}
```

```expect
fail: could not establish `defined((p - q))`
```
