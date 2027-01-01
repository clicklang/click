# A pointer is compared after a loop stores integers elsewhere

`y->p` holds an older pointer. The loop stores integers it read from memory, which
may be parts of the new block's pointer, but only in cells apart from `y->p`.

```c filename=t.c
#include <stdlib.h>
union word { int *p; int half[2]; };
struct box { int n; int m; };
int *make(void);
int f(struct box *b, int *r, union word *x, union word *y) {
    int *m = make();
    int i = 0;
    int same;
    x->p = m;
    y->p = r;
    while (i < 2) {
        b->n = b->m;
        x->half[1] = b->n;
        i = i + 1;
    }
    same = y->p == r;
    free(m);
    return same;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b, int32* r, union word* x, union word* y) {
    owns *b;
    owns *x;
    owns *y;
    views r[0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        invariant y->p == r;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
