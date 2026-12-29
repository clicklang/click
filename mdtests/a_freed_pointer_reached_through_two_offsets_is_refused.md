# A freed pointer reached through two offsets is refused

Each precondition gives one displacement; together they place `r` inside the block.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q, int *r) {
    free(p);
    return r == 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q, int32* r) {
    requires q == p + 1;
    requires r == q + 1;
    consumes p[0..3];
    consumes allocation(p, 12);
    ensures result == 0 or result == 1;
}
```

```expect
fail: use of a pointer into a freed allocation
```
