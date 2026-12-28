# a loop may free a local set through its address

Each pass sets `d` through `slot` and frees it last. The next pass sets it again
before using it, so the freed value it starts with is never used.

```c filename=t.c
#include <stdlib.h>
int f(int n) {
    int i = 0;
    int c = 0;
    int *d = 0;
    int **slot = &d;
    while (i < 2) {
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
pass
```
