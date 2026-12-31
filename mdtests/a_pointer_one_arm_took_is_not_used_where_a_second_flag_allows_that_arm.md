# A pointer one arm took is not used where a second flag allows that arm

The contract says that at least one flag is set, so both may be. Then `z` is `p`, which
`free(p)` has ended.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int *q, int c, int d) {
    int u = 0;
    int *z = q;
    if (c) {
        z = p;
    }
    free(p);
    if (d) {
        u = z == 0;
    }
    free(q);
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q, int32 c, int32 d) {
    requires c != 0 or d != 0;
    consumes *p;
    consumes allocation(p, 4);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
