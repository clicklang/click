# A field cleared after its block is freed is usable after the loop

No pass ends with `b->p` in a freed block, and none leaves `b->q` in one.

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
            b->p = 0;
        }
        i = i + 1;
    }
    return b->p == b->q;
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
pass
```
