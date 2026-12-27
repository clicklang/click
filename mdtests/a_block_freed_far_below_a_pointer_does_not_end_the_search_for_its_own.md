# A block freed far below a pointer does not end the search for its own

`x - 9` names an unrelated freed block. `x` lies in the one at `q`, two
equalities away.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *q, int *r, int *z) {
    free(x - 9);
    free(q);
    return z == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* q, int32* r, int32* z) {
    requires z == x;
    requires x == r + 1;
    requires r == q + 1;
    consumes (x - 9)[0..1];
    consumes allocation(x - 9, 4);
    consumes q[0..4];
    consumes allocation(q, 16);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
