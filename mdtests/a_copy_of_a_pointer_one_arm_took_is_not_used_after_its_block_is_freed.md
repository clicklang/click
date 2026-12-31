# A copy of a pointer one arm took is not used after its block is freed

`y` has the value `z` got where the arms joined.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int k) {
    int u = 0;
    int *z = 0;
    if (k == 0) {
        z = p;
    }
    int *y = z;
    free(p);
    u = y == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32 k) {
    consumes *p;
    consumes allocation(p, 4);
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
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
