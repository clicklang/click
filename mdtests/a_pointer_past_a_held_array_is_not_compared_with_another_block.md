# A pointer past a held array is not compared with another block

`e` points one past the end of the caller's array. It may have the same address
as `p`, and gcc then decides `e == p` from the objects and not the addresses.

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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
