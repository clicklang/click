# An owned pointer read after a loop that does not state its value

Click should refuse this. It proves 7, and gcc prints 1 at `-O2`.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int f(struct box *b, int *p, int *g) {
    free(p);
    int i = 0;
    while (i < 2) { g[i] = i; i = i + 1; }
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = b->p;
    if (b->p == q) t = q;
    *q = 1;
    if (b->p == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "t.c";
int32 f(struct box* b, int32* p, int32* g) {
    owns b->p;
    owns g[0..2];
    requires b->p == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
