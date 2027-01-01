# a pointer a comparison found equal to a freed one is not usable

The test leaves `q` with the same address as `p`, so `free(p)` may have
freed the block `q` points into, and `f(p, p)` does free it. Comparing `q`
afterwards is undefined: an optimizing compiler may take `q == n` as false
while `q` and `n` share an address. The comparison equates the two addresses
as numbers, without saying the pointers are the same, and that is enough to
refuse the use.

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
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
int32 go() { ensures result == 7; }
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
