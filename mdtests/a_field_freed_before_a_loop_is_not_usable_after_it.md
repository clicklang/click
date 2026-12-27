# A field freed before a loop is not usable after it

The loop writes `b->q` and forgets the whole of `*b`. Nothing says that a pass
set `b->p`, so it may still hold the pointer freed before the loop.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b, int *k) {
    free(k);
    int i = 0;
    while (i < 2) {
        b->q = 0;
        i = i + 1;
    }
    return b->p == 0;
}
```

```click
verifying "t.c";

int32 f(struct box* b, int32* k) {
    owns *b;
    consumes allocation(k, 4);
    consumes k[0..1];
    requires b->p == k;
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
