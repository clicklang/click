# A pointer two joins left is not used after its block is freed

The second join gives `z` a value that may still be the one the first arm took.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int k) {
    int u = 0;
    int *z = 0;
    if (k == 0) {
        z = p;
    }
    if (k == 1) {
        z = 0;
    }
    free(p);
    u = z == 0;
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
