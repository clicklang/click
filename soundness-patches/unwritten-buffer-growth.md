# Reads cost more for each unwritten buffer beside them, on master

Noted only, not worked on. It has nothing to do with rows 347-353; master 86c7faf888 already does it.

Six reads `t = z[1];` of one written buffer, beside N - 1 buffers nobody wrote. The numbers are
the work units of the C statements for N = 4, 8, 16 and 32; `z` means the read goes through a
second name (`requires z == p0`), `p0` that it doesn't.

```
click-master length 4 read through p0 [1582, 1702, 1942, 2423]
click-master length 4 read through z [32050, 60914, 118642, 234099]
click-master length n read through p0 [13467, 22037, 39173, 73448]
click-master length n read through z [14241, 22859, 40091, 74558]
```

For N = 3 and length 4 the program is:

```c
int f(int *p0, int *p1, int *p2, int *z, unsigned long n) {
    int t; t = 0;
    t = z[1]; t = z[1]; t = z[1]; t = z[1]; t = z[1]; t = z[1];
    return 0;
}
```
```click
int32 f(int32* p0, int32* p1, int32* p2, int32* z, uint64 n) {
    requires z == p0;
    requires 1 < n and n < 100;
    owns p0[0..4];
    owns uninitialized(p1[0..4]);
    owns uninitialized(p2[0..4]);
}
```

The growth is linear, but steep: with length 4, each unrelated buffer adds about 7,200 units to the
six reads through `z`, against about 30 through `p0`. With variable length it is about 2,150 either way.

The variable-length rows use `[0..n]` in place of `[0..4]`. The step responsible has not been found.
Measure with `click profile --threshold 1ms --top 90 p.click`, adding up the lines named
`verification statement`.
