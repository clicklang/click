# Pointers compared before the free keep the answer

The way round when nothing says what `q` points to.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    int r = q == p;
    free(p);
    int *n = malloc(4);
    if (n != 0) {
        free(n);
    }
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires q == p or address(q) != address(p);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
