# A pointer one arm took is compared after its block is freed

After the arms join, `z` is `p` or null. The comparison with null gives a result on both paths.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int k) {
    int u = 0;
    int *z = 0;
    if (k == 0) {
        z = p;
    }
    free(p);
    u = z == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32 k) {
    consumes *p;
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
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
