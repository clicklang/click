# Pointers in one allocation can be too far apart to subtract

C11 6.5.6p9 defines `q - r` only when the distance fits `ptrdiff_t`. Each
offset here fits, and both pointers are in one allocation, but they are
10^19 bytes apart.

```click
theorem too_far(p: uint8*, q: uint8*, r: uint8*) {
    requires p != 0 and q != 0 and r != 0 and same_allocation(q, r);
    requires q == p + 5000000000000000000i64;
    requires r == p + (-5000000000000000000i64);
    ensures defined(q - r) by { close(); }
}
```

```expect
fail: could not establish `defined((q - r))`
```
