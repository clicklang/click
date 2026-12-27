# A field a loop pass leaves freed is not usable after it

Each pass that gets a block leaves `b->p` pointing into it once it is freed.
The loop forgets what `b->p` holds, so the read after the loop is refused for
the pointer some pass may have left there.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b) {
    int i = 0;
    while (i < 2) {
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
        }
        i = i + 1;
    }
    return b->p == 0;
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
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
