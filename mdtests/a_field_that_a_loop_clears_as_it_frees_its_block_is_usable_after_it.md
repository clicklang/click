# A field that a loop clears as it frees its block is usable after it

`b->p` held `m` before the loop. Each pass that frees `m` also clears `b->p`, so
no way out of the loop leaves it pointing into the freed block. `b->q` held a
block that the loop does not free.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b, int *r) {
    int *m = make();
    b->p = m;
    b->q = r;
    int i = 0;
    while (i < 1) {
        free(m);
        b->p = 0;
        i = i + 1;
    }
    return (b->p == 0) + (b->q == r);
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b, int32* r) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        invariant b->q == r;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
