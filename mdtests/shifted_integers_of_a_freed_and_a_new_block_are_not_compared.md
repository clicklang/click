# Integers displaced from a freed and a new block are not compared

Adding 1 to both sides changes nothing: GCC 13.3 and Clang 18.1 at `-O2` decide
the comparison from the blocks.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int f(int *p) {
    uintptr_t u = (uintptr_t)p;
    free(p);
    int *q = malloc(4);
    if (q == 0) return 0;
    uintptr_t v = (uintptr_t)q;
    int r = u + 1 == v + 1;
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
fail: using an integer made from a pointer with another integer requires the pointer to be live or null
```
