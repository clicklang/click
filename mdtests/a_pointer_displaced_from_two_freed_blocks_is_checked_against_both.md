# A pointer displaced from two freed blocks is checked against both

The first equality puts `x` outside the block at `a`. The second puts it inside
the one at `b`.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *a, int *b) {
    free(a);
    free(b);
    return x == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* a, int32* b) {
    requires x == a + 10;
    requires x == b + 1;
    consumes a[0..2];
    consumes allocation(a, 8);
    consumes b[0..2];
    consumes allocation(b, 8);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
