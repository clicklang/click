# A new block a loop passed on as an expression is not compared with a stale pointer

`set` stores what it is given. The loop gives it the new block's pointer, though
its argument is not the variable `m` itself.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
void set(struct box *b, int *x);
int f(struct box *b, int *r) {
    int *m = make();
    int i = 0;
    while (i < 1) {
        int *n = m + 0;
        set(b, n);
        i = i + 1;
    }
    int same = b->p == r;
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

extern void set(struct box* b, int32* x) {
    owns b->p;
    ensures b->p == x;
}

int32 f(struct box* b, int32* r) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns *b;
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
