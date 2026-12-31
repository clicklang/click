# A pointer is used after a break that replaced its block

`refill` frees the block at `b->p`. The pass that calls it reads `x` again and
leaves the loop. Where the loop ends without that, nothing freed the old `x`.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };

/* Frees b->p and stores a new block there. */
void refill(struct box *b);

int in_loop(struct box *b, int n, int empty) {
    int u = 0;
    int *x = b->p;
    int k = 0;
    while (k < n) {
        if (empty) {
            refill(b);
            x = b->p;
            break;
        }
        k = k + 1;
    }
    u = x == 0;
    return u;
}
```

```click
verifying "t.c";

resource full(b: struct box*) {
    field q: int32*;
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
    fact b->p == q;
}

extern void refill(struct box* b) {
    consumes h: full(b);
    produces g: full(b);
}

int32 in_loop(struct box* b, int32 n, int32 empty) {
    requires 0 <= n;
    owns h: full(b);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - k;
        invariant 0 <= k and k <= n;
        owns h: full(b);
        invariant b->p == x;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
