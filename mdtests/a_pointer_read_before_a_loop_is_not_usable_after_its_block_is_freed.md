# A pointer read before a loop is not usable after its block is freed

The loop may not run at all, so `b[0]` may still be `x` at the free.

```c filename=t.c
#include <stdlib.h>
int f(int **b, int *w, int n) {
    int *x = b[0];
    int i = 0;
    while (i < n) {
        w[0] = 1;
        i = i + 1;
    }
    free(b[0]);
    return x == w;
}
```

```click
verifying "t.c";

resource boxed(b: int32**) {
    owns b[0..1];
    owns b[0][0..1];
    owns allocation(b[0], 4);
}

int32 f(int32** b, int32* w, int32 n) {
    consumes boxed(b);
    produces b[0..1];
    owns w[0..1];
    requires 0 <= n;
    ensures 0 == 0;
} by {
    unfold(boxed(b));
    step();
    step();
    fold(boxed(b));
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    unfold(boxed(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
