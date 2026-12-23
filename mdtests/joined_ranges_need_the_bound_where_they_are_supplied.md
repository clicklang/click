# A bound on an earlier value does not let three ranges join

`h` knows that `n` was at most 1000 on entry. It then sets `n` to `b`, about
which nothing is known, so the three pieces can together be longer than one
range may be. The bound `g` reads from its range is owed for the value `n` has
at the call.

```c filename=moment.c
int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int m, int k, int b, int n) { n = b; return g(o, 0, n); }
```

```click
verifying "moment.c";
int32 g(int32* o, int32 lo, int32 hi) {
    owns o[lo..hi];
    requires lo < hi;
    ensures result == 1;
}
int32 h(int32* o, int32 m, int32 k, int32 b, int32 n) {
    requires 0 < m and m < k and k < b;
    requires 0 < n and n <= 1000;
    owns o[0..m];
    owns o[m..k];
    owns o[k..b];
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns o[0..b]`
```
