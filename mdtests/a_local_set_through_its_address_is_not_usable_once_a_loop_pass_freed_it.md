# a local set through its address is not usable once a loop pass freed it

The second pass compares `d` while it still points to the block the first pass
freed.

```c filename=t.c
#include <stdlib.h>
int f(int n) {
    int i = 0;
    int c = 0;
    int *d = 0;
    int **slot = &d;
    while (i < 2) {
        if (i > 0) c = d == 0;
        int *m = malloc(4);
        if (m == 0) return 1;
        *slot = m;
        *d = 1;
        c = *d;
        if (d != 0) free(d);
        i = i + 1;
    }
    return c;
}
```

```click
verifying "t.c";
int32 f(int32 n) {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
