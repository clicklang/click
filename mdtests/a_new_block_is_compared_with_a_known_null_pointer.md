# A new block is compared with a pointer known to be null

A comparison with a null value is a null test, and a block `malloc` returned is not null.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    free(p);
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires q == 0;
    ensures result == 0;
}
```

```expect
pass
```
