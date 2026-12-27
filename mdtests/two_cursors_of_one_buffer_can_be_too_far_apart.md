# Two cursors of one buffer can be too far apart

The control for `two_cursors_of_one_buffer_have_a_defined_distance.md`: without
a bound on `end`, the distance need not fit `ptrdiff_t`.

```click
theorem t(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires a != 0 and b != 0;
    requires same_allocation(a, b);
    requires a == p + i and b == p + end;
    requires i < end;
    ensures defined(b - a) by { close(); }
}
```

```expect
fail: could not establish `defined((b - a))`
```
