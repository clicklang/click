# An element a loop left freed is not usable after it

The loop writes `a[0]` and `a[1]`, and may leave either in a freed block.

```c filename=t.c
#include <stdlib.h>
int f(int **a) {
    int i = 0;
    while (i < 2) {
        int *m = malloc(4);
        if (m != 0) {
            a[i] = m;
            free(m);
        }
        i = i + 1;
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
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
