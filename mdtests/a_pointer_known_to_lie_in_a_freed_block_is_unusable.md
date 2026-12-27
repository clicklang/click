# A pointer known to lie in a freed block is unusable

The block is freed by its own name `y`. The contract puts `x` one element into it.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *y) {
    free(y);
    return x == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* y) {
    requires y == x - 1;
    consumes y[0..2];
    consumes allocation(y, 8);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
