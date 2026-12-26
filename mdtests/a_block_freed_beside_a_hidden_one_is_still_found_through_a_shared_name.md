# A block freed beside a hidden one is still found through a shared name

`z` equals `x`, which names the hidden block, and points into the block at `q`.

```c filename=t.c
#include <stdlib.h>
void ec(int *x);
int f(int *x, int *q, int *r, int *z) {
    ec(x);
    free(q);
    return z == 0;
}
```

```click
verifying "t.c";

resource before(x: int32*) {
    let w: int32* where w == x - 9;
    owns w[0..1];
    owns allocation(w, 4);
}

extern void ec(int32* x) { consumes before(x); }

int32 f(int32* x, int32* q, int32* r, int32* z) {
    requires z == x;
    requires x == r + 1;
    requires r == q + 1;
    consumes q[0..4];
    consumes allocation(q, 16);
    consumes before(x);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
