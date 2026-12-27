# A local a loop copies a freed pointer into is not read through its address

The pass reads `l` through `pp`, so the next one would read the freed pointer.

```c filename=t.c
#include <stdlib.h>
int f(int *p) {
    int i = 0;
    int u = 0;
    int *l = 0;
    int **pp = &l;
    free(p);
    while (i < 3) {
        u = *pp == 0;
        l = p;
        i = i + 1;
    }
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* p) {
    requires p != 0;
    consumes p[0..1];
    consumes allocation(p, 4);
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
            step();
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the next pass of the loop may read the local `l`, which this pass leaves pointing into a freed allocation
```
