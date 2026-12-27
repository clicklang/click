# A loop pass cannot read a local the last pass left freed

The second pass compares `z`, which the first left pointing into the block it
freed.

```c filename=t.c
#include <stdlib.h>
int f(void) {
    int *z = 0;
    int i = 0;
    int c = 0;
    while (i < 2) {
        c = z == 0;
        int *m = malloc(4);
        if (m == 0) break;
        z = m;
        free(m);
        i = i + 1;
    }
    return c;
}
```

```click
verifying "t.c";

int32 f() {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: the next pass of the loop may read the local `z`, which this pass leaves pointing into a freed allocation
```
