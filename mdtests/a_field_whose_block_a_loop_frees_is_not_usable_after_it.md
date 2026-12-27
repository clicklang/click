# A field whose block a loop frees is not usable after it

The loop frees `m` and never writes `b->p`, which held `m` before the loop. So
`b->p` still points into the freed block when the loop is done.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b) {
    int *m = make();
    b->p = m;
    int i = 0;
    while (i < 1) {
        free(m);
        i = i + 1;
    }
    return b->p == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
