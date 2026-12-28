# A new block an arm left in a local is not compared with a stale pointer

After the `if`, `z` may be the new block, and nothing shows that `q` points to a
live object.

```c filename=t.c
#include <stdlib.h>
int f(int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *z = q;
    if (c) {
        z = n;
    }
    int r = z == q;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* q, int32 c) {
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(statement(3).entry);
    branch {
        true => { step(); }
        false => { }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
