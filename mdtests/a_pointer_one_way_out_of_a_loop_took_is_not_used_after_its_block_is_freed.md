# A pointer one way out of a loop took is not used after its block is freed

The loop ends with `z` equal to `p` at the `break`, and null otherwise.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int k) {
    int u = 0;
    int *z = 0;
    int i = 0;
    while (i < k) {
        if (i == 3) {
            z = p;
            break;
        }
        i = i + 1;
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
    step();
    step();
    loop {
        decreases k - i;
        invariant z == 0;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
