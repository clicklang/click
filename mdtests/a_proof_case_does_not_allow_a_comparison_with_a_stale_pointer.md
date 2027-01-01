# A proof case does not allow a comparison with a pointer that may be stale

In the first case the two addresses are equal, so the answer of `q == n` is decided. It is
still refused: equal addresses do not make `q` a pointer to the new block.

```c filename=t.c
#include <stdlib.h>
int *mk0(void);
int f(int *p, int *q) {
    free(p);
    int *n = mk0();
    int d = q == n;
    free(n);
    return d;
}
```

```click
verifying "t.c";

extern int32* mk0() {
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != 0;
}

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    if (q as uint64) == (n as uint64) {
        step_until(function.exit);
    } else {
        step_until(function.exit);
    }
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
