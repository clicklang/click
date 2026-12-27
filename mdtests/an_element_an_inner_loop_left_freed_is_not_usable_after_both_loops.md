# An element an inner loop left freed is not usable after both loops

The inner loop may leave `a[0]` and `a[1]` in freed blocks. The outer pass
clears only `a[0]`, so `a[1]` stays as the inner loop left it.

```c filename=t.c
#include <stdlib.h>
int f(int **a) {
    int n = 0;
    int i = 0;
    while (n < 2) {
        i = 0;
        while (i < 2) {
            int *m = malloc(4);
            if (m != 0) {
                a[i] = m;
                free(m);
            }
            i = i + 1;
        }
        a[0] = 0;
        n = n + 1;
    }
    return a[1] == 0;
}
```

```click
verifying "t.c";

int32 f(int32** a) {
    owns a[0..4];
    ensures result == 0 or result == 1;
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
