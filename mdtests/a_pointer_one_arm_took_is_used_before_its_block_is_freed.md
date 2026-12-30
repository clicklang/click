# A pointer one arm took is used before its block is freed

After the arms join, `z` is `p` or null. Freeing `q` ends neither, and `z` gets
a new value after `p` is freed.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q, int k) {
    int u = 0;
    int *z = 0;
    if (k == 0) {
        z = p;
    }
    free(q);
    u = z == 0;
    free(p);
    z = 0;
    u = z == 0;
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
    step_until(function.exit);
    close();
}
```

```expect
pass
```
