# A returned struct is copied to a bounded element

With `k` in range every path of the copy stays in `a`.

```c filename=copy.c
struct s { int x; };
struct s g(void) {
    struct s r;
    r.x = 1;
    return r;
}
int f(int k) {
    struct s a[2];
    struct s *p = a;
    *(p + k) = g();
    return 5;
}
```

```click
verifying "copy.c";

struct s g() {
    ensures result.x == 1;
}

int32 f(int32 k) {
    requires 0 <= k and k < 2;
    ensures result == 5;
}
```

```expect
pass
```
