# A loop pass cannot read a field the last pass left freed

The second pass compares the pointer that the first one left in `b->p`.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b) {
    int r = 0;
    int i = 0;
    while (i < 2) {
        if (i > 0) {
            r = b->p == 0;
        }
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
        }
        i = i + 1;
    }
    return r;
}
```

```click
verifying "t.c";

int32 f(struct box* b) {
    owns *b;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant r == 0 or r == 1;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: the next pass of the loop may read a pointer cell that this pass leaves pointing into a freed allocation
```
