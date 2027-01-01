# a pointer a comparison found equal to a freed one is not usable

`f(p, p)` frees the block `q` points into, and `malloc` may put `n` at the same
address. GCC 13.3 then takes `q == n` both ways at `-O2` and `go` returns 1, not
7. `viewable(q[0..1])` was true at entry and says nothing after the free, even
though no fact says that `q` was freed.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    if (q != p) { free(p); return 7; }
    free(p);
    int *n = malloc(4);
    if (n == 0) return 7;
    int *t = q;
    if (q == n) t = n;
    *n = 1;
    if (q == n) *t = 7; else *n = 7;
    int x = *n;
    free(n);
    return x;
}

int go(void) {
    int *p = malloc(4);
    if (p == 0) return 7;
    *p = 0;
    return f(p, p);
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    requires viewable(q[0..1]);
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
int32 go() { ensures result == 7; }
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
