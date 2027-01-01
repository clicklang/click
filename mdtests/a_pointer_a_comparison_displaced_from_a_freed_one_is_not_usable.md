# A pointer a comparison displaced from a freed one is not usable

The comparison puts `a` one element after `q`, which is in the freed block.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q, int *a) {
    if (a == q + 1) {
        free(p);
        return a == 0;
    }
    free(p);
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q, int32* a) {
    requires q == p + 3;
    consumes p[0..6];
    consumes allocation(p, 24);
    ensures 0 == 0;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
