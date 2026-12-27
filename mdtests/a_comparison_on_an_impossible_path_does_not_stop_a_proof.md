# A comparison on an impossible path does not stop a proof

`q == p` and `q == 0` contradict `p != 0`. Null is not the address of a live object, but
that fact may not remove the only outcome of the comparison.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    int u = 0;
    if (q == p) {
        if (q == 0) {
            u = q == p;
        }
    }
    free(p);
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
    requires q == p or address(q) != address(p);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
