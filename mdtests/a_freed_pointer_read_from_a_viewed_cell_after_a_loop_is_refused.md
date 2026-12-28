# A freed pointer read from a viewed cell after a loop is refused

Neither the loop nor the call can write the viewed cell, so it still holds the
freed pointer.

```c filename=box.c
#include <stdlib.h>
struct box { int *p; };
void set(int *g) { *g = 1; }
int f(struct box *b, int *p, int *g) {
    free(p);
    int i = 0;
    while (i < 2) { g[i] = i; i = i + 1; }
    set(g);
    int *r = b->p;
    if (r == 0) return 1;
    return 0;
}
```

```click
verifying "box.c";
void set(int32* g) { owns g[0..1]; }
int32 f(struct box* b, int32* p, int32* g) {
    views b->p;
    owns g[0..2];
    requires b->p == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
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
