# A pointer past a held array stays usable beside a freed block

`e` points one past the end of the caller's array, which `f` still holds. It may
have the same address as `p`, but it does not point into the block at `p`, so
`free(p)` leaves it usable.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    int *e = q + 4;
    if (e == p) {
        free(p);
        return e == 0;
    }
    free(p);
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    views q[0..4];
    ensures 0 <= result;
}
```

```expect
pass
```
