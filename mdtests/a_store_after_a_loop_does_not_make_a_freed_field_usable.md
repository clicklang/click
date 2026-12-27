# A store after a loop does not make a freed field usable

The loop may leave `b->p` pointing into a freed block. The store to `c->p`, which
the function holds apart from it, changes nothing about that.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
int f(struct box *b, struct box *c) {
    int i = 0;
    while (i < 2) {
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
        }
        i = i + 1;
    }
    c->p = 0;
    return b->p == 0;
}
```

```click
verifying "t.c";

int32 f(struct box* b, struct box* c) {
    owns b->p;
    owns c->p;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
