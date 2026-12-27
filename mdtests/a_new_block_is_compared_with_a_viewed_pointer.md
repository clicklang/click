# A new block is compared with a pointer to an object the function views

`views q[0..1]` says `q` is to a live object, which `malloc` does not return.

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
    views q[0..1];
    ensures result == 0;
}
```

```expect
pass
```
