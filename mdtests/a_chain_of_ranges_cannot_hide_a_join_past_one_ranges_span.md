# A chain cannot hide the one join that is too long

Four pieces run from `a` to `b`. The first and last are one cell each, and
the two in the middle are 600,000,000 `int32` cells each, so only joining
those two passes the 1,073,741,823 cells one range may hold. The range `h`
supplies contains them, so it is too long as well.

```c filename=chain.c
int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int a, int b) { return g(o, a, b); }
```

```click
verifying "chain.c";
int32 g(int32* o, int32 lo, int32 hi) {
    owns o[lo..hi];
    requires lo < hi;
    ensures result == 1;
}
int32 h(int32* o, int32 a, int32 b) {
    requires a == -600000001 and b == 600000001;
    owns o[a..a + 1];
    owns o[a + 1..0];
    owns o[0..b - 1];
    owns o[b - 1..b];
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns o[a..b]`
```
