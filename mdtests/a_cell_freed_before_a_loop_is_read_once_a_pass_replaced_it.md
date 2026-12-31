# A cell freed before a loop is read once a pass replaced it

The invariant says what `a[0]` holds once the last pass is done, and the loop may not run
zero times.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int n, int c) {
    int i = 0;
    int u = 0;
    free(a[0]);
    while (i < n) {
        a[0] = 0;
        i = i + 1;
    }
    u = a[0] == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32 n, int32 c) {
    requires 0 < n;
    owns a[0..1];
    consumes allocation(a[0], 4);
    consumes a[0][0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant i < n or a[0] == 0;
        owns a[0..1];
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
