# Two adjacent ranges that fit together are one range

`h` bounds each half and `whole` bounds the total. Either way the two halves
together stay within the 1,073,741,823 `int32` cells one range may hold.

```c filename=joined.c
int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int n) { return g(o, -n, n); }
int whole(int *o, int mid, int hi) { return g(o, 0, hi); }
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
    requires n <= 500000000;
    ensures result == 1;
}
int32 whole(int32* o, int32 mid, int32 hi) {
    owns o[0..mid];
    owns o[mid..hi];
    requires mid < hi;
    requires hi <= 1073741823;
    ensures result == 1;
}
```

```expect
pass
```
