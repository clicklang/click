# A selected struct copied into `a[i]` may change `a[1]`

The conditional copy writes `a[i]`, which is `a[1]` when `i == 1`, so the value
cached for `a[1].x` before the copy does not survive it. The copy used to keep
that cached value, and the false claim verified; `f(0, 1)` returns 2.

```c filename=copy.c
struct s { int x; int y; };
int f(int c, int i) {
    struct s v; struct s w; struct s a[2];
    v.x=1;v.y=1;w.x=2;w.y=2;
    a[0].x=1; a[0].y=1; a[1].x=1; a[1].y=1;
    struct s *p = a;
    p = p + i;
    *p = c ? v : w;
    return a[1].x;
}
```

```click
verifying "copy.c";

int32 f(int32 c, int32 i) {
    requires c == 0;
    requires 0 <= i;
    requires i < 2;
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
