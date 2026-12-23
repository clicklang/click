# A struct argument read from an unbounded element is refused

Passing `*(p + k)` by value reads outside `a` when `k` is out of range. The
call proves nothing about `k`.

```c filename=copy.c
struct s { int x; };
int h(struct s v) { return v.x; }
int f(int k) {
    struct s a[2];
    a[0].x = 1;
    a[1].x = 1;
    struct s *p = a;
    h(*(p + k));
    return 5;
}
```

```click
verifying "copy.c";

int32 h(struct s v) {
    ensures result == v.x;
}

int32 f(int32 k) {
    ensures 0 <= k and k <= 2;
}
```

```expect
fail: requires proof excluding pointer arithmetic left the pointed-to object
```
