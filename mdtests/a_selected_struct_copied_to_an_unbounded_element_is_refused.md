# A selected struct copied to an unbounded element is refused

The copy of `c ? v : w` writes outside `a` when `k` is out of range. It proves
nothing about `k`.

```c filename=copy.c
struct s { int x; };
int f(int c, int k) {
    struct s v;
    struct s w;
    struct s a[2];
    v.x = 1;
    w.x = 2;
    struct s *p = a;
    *(p + k) = c ? v : w;
    return 5;
}
```

```click
verifying "copy.c";

int32 f(int32 c, int32 k) {
    ensures 0 <= k and k <= 2;
}
```

```expect
fail: requires proof excluding pointer arithmetic left the pointed-to object
```
