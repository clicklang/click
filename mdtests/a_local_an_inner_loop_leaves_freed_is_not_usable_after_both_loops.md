# a local an inner loop leaves freed is not usable after both loops

`z` ends pointing into the last block that an inner pass freed.

```c filename=t.c
#include <stdlib.h>
int f(int *q) {
    int n = 0;
    int i = 0;
    int *z = 0;
    while (n < 2) {
        i = 0;
        while (i < 2) {
            int *m = malloc(4);
            if (m == 0) return 1;
            z = m;
            free(m);
            i = i + 1;
        }
        n = n + 1;
    }
    return z == 0;
}
```

```click
verifying "t.c";
int32 f(int32* q) {
    views q[0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= n and n <= 2;
        invariant 0 <= i and i <= 2;
        decreases 2 - n;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= n and n <= 2;
                invariant 0 <= i and i <= 2;
                decreases 2 - i;
            }
        }
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
