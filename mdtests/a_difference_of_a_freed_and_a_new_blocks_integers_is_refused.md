# The difference of a freed and a new block's integers is refused

Testing the difference against 0 asks whether the addresses are equal. GCC 13.3 and
Clang 18.1 at `-O2` decide it from the blocks.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *p) {
    uintptr_t u = (uintptr_t)p;
    free(p);
    int *q = malloc(4);
    if (q == 0) return 0;
    uintptr_t v = (uintptr_t)q;
    int r = v - u == 0;
    free(q);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
