# A pointer compared unequal to a block is used after that block is freed

`z` is `p` or `q`. Where the two differ, `z` is not `p`, so the free of `p` leaves it
usable.

```c filename=t.c
#include <stdlib.h>

int f(int *p, int *q, int k) {
    int *z = q;
    int u = 0;
    if (k) {
        z = p;
    }
    if (z != p) {
        free(p);
        u = z == 0;
    } else {
        free(p);
    }
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q, int32 k) {
    consumes *p;
    consumes allocation(p, 4);
    owns *q;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch ensuring { fact viewable(z[0..1]); } {
        true => { step(); have viewable(z[0..1]) by { close(); } }
        false => { have viewable(z[0..1]) by { close(); } }
    }
    branch {
        true => {
            step();
            step();
        }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
