# A freed block is found past any number of unrelated equalities

The last equality puts `x` inside the block at `b`. The others tie `x` and `b`
to pointers that were never freed.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *b, int *n0, int *n1, int *n2, int *n3) {
    free(b);
    return x == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* b, int32* n0, int32* n1, int32* n2, int32* n3) {
    requires x == n0 + 20;
    requires b == n1 + 23;
    requires x == n2 + 26;
    requires b == n3 + 29;
    requires x == b + 1;
    consumes b[0..2];
    consumes allocation(b, 8);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
