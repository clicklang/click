# Two adjacent ranges longer than one range may be are not one range

Each half fits a 32-bit byte span, but together they can be 2,000,000,000
`int32` cells. `g` reads the 1,073,741,823-cell limit from the range it owns,
so a caller holding the halves owes it. Without it, `h` returned 2 while Click
proved 1.

```c filename=joined.c
int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int n) { return g(o, -n, n); }
```

```click
verifying "joined.c";
int32 g(int32* o, int32 lo, int32 hi) {
    owns o[lo..hi];
    requires lo < hi;
    ensures result == 1;
}
int32 h(int32* o, int32 n) {
    owns o[-n..0];
    owns o[0..n];
    requires 0 < n;
    requires n <= 1000000000;
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns o[(0 - n)..n]`
```
