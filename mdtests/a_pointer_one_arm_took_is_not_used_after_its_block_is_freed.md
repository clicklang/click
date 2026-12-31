# A pointer one arm took is not used after its block is freed

After the arms join, `z` is `p` or null. On the path through the first arm the comparison
reads a freed pointer.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int k) {
    int u = 0;
    int *z = 0;
    if (k == 0) {
        z = p;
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
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
