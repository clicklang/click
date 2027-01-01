# An invariant says that a pointer is not a loop's new block

The loop head forgets `z`, and the body makes blocks. `z == p` says that `z` is
the pointer `f` was given, so it may be compared with any pointer.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    int *z = p;
    int n = 0;
    while (n < 2) {
        int *m = malloc(4);
        if (m != 0) { z = m; free(m); }
        z = p;
        n = n + 1;
    }
    return z == q;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    owns p[0..1];
    owns allocation(p, 4);
    views q[0..1];
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= n and n <= 2;
        invariant z == p;
        decreases 2 - n;
    }
    step_until(function.exit); close();
}
```

```expect
pass
```
