# A pointer into a live array that a loop moves is used after a free

`z` ends one past the last element of `q`. The invariant says where it is, so the free
of another block leaves it usable.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int *q) {
    int *z = q;
    int i = 0;
    while (i < 3) {
        i = i + 1;
        z = q + i;
    }
    free(p);
    return z == q;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    consumes *p;
    consumes allocation(p, 4);
    owns q[0..3];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant z == q + i;
        owns q[0..3];
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
