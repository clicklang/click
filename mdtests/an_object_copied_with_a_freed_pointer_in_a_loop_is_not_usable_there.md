# An object copied with a freed pointer in a loop is not usable there

The copy takes the freed pointer in `b->p` to `c->p`, though no store names
`c->p`.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b, struct box *c) {
    int i = 0;
    while (i < 2) {
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
            *c = *b;
            b->p = 0;
        }
        i = i + 1;
    }
    return c->p == 0;
}
```

```click
verifying "t.c";

int32 f(struct box* b, struct box* c) {
    owns *b;
    owns *c;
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
