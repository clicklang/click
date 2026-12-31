# A pointer one arm took is used where that arm was not taken

After the arms join, `z` is `p` or `q`. It is `p` only if `k` was zero, so where
`k` is not zero it is still usable after `free(p)`.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q, int k) {
    int u = 0;
    int *z = q;
    if (k == 0) {
        z = p;
    }
    free(p);
    if (k != 0) {
        u = z == 0;
    }
    free(q);
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q, int32 k) {
    consumes *p;
    consumes allocation(p, 4);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
