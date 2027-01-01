# A pointer a comparison displaced past a freed block stays usable

The comparison puts `a` one element after `q`, which is past the freed block.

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
    requires q == p + 8;
    views q[0..2];
    consumes p[0..6];
    consumes allocation(p, 24);
    views a[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
