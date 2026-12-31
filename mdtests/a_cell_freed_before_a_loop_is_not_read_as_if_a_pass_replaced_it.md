# A cell freed before a loop is not read as if a pass replaced it

No pass has to store to `a[0]`, so after the loop it may still hold the pointer that was
freed before it.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int n, int c) {
    int i = 0;
    int u = 0;
    free(a[0]);
    while (i < n) {
        if (c) { a[0] = 0; }
        i = i + 1;
    }
    u = a[0] == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32 n, int32 c) {
    requires 0 <= n;
    owns a[0..1];
    consumes allocation(a[0], 4);
    consumes a[0][0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        owns a[0..1];
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the cell it is read from held such a pointer before a loop
```
