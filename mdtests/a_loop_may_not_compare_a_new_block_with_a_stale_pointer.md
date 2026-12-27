# A loop may not compare a new block with a pointer that may be stale

The `if` is refused in a loop body as it is outside one.

```c filename=t.c
#include <stdlib.h>
int *mk0(void);
int f(int *p, int *q) {
    free(p);
    int *n = mk0();
    int d = 0;
    int i = 0;
    while (i < 1) {
        if (q == n)
            d = 1;
        i = i + 1;
    }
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
    step_until(loop(0).entry);
    loop {
        invariant d == 0 or d == 1;
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
