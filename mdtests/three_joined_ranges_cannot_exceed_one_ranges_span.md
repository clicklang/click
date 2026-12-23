# Three adjacent ranges longer than one range may be are not one range

Each piece fits a 32-bit byte span, and together they are 2,000,000,000
`int32` cells. `g` reads the 1,073,741,823-cell limit from the range it owns,
so `h` cannot supply the three pieces as one range: `g` would return 2 where
its contract says 1.

```c filename=three.c
int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int a, int m, int k, int b) { return g(o, a, b); }
```

```click
verifying "three.c";
int32 g(int32* o, int32 lo, int32 hi) {
    owns o[lo..hi];
    requires lo < hi;
    ensures result == 1;
}
int32 h(int32* o, int32 a, int32 m, int32 k, int32 b) {
    requires a == 0 and m == 1000000000 and k == 1500000000;
    requires b == 2000000000;
    owns o[a..m];
    owns o[m..k];
    owns o[k..b];
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns o[a..b]`
```
