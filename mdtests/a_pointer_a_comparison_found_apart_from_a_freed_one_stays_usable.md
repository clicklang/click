# a pointer a comparison found apart from a freed one stays usable

On the last path `q` is known not to be `p`, so `free(p)` leaves it usable. A
pointer the caller passed cannot point into a block allocated here either: one
that compares equal to `n` is at the end of another object, and `free(n)`
leaves it usable too.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    if (q == p) { free(p); return 7; }
    int *n = malloc(4);
    if (n == 0) { free(p); return q == 0; }
    if (q == n) { free(n); free(p); return q == 0; }
    free(n);
    free(p);
    return q == 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 <= result;
}
```

```expect
pass
```
