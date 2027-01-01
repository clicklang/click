# A pointer read before a loop is usable until its block is freed

The use comes before the free.

```c filename=t.c
#include <stdlib.h>
int f(int **b, int *w, int n) {
    int *x = b[0];
    int i = 0;
    while (i < n) {
        w[0] = 1;
        i = i + 1;
    }
    int r = x == w;
    free(b[0]);
    return r;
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
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant b[0] == x;
    }
    step();
    have viewable(x[0..1]) by { observe(x[0..1]); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
