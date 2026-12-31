# A pointer a call may return is used after another block is freed

`z` is `p` or null, so freeing `q` leaves it usable.

```c filename=t.c
#include <stdlib.h>
int *find(int *q, int k);
int f(int *p, int *q, int k) {
    int u = 0;
    int *z = find(p, k);
    free(q);
    u = z == 0;
    free(p);
    return u;
}
```

```click
verifying "t.c";

extern int32* find(int32* q, int32 k) {
    ensures result == q or result == 0;
}

int32 f(int32* p, int32* q, int32 k) {
    consumes *p;
    consumes allocation(p, 4);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
