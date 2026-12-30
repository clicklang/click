# A new block copied in halves after a loop is not compared with a stale pointer

The loop stores only a count, but a read after it no longer knows `x`. The two stores after it copy the new block's
pointer from `x` to `y`.

```c filename=t.c
#include <stdlib.h>
union word {
    int *p;
    int half[2];
};
int *make(void);
int f(union word *x, union word *y, int *r, int *n) {
    int *m = make();
    x->p = m;
    y->p = r;
    int j;
    for (j = 0; j < 2; j++) {
        *n = j;
    }
    y->half[0] = x->half[0];
    y->half[1] = x->half[1];
    int same = y->p == r;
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

int32 f(union word* x, union word* y, int32* r, int32* n) {
    owns *x;
    owns *y;
    owns *n;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= j and j <= 2;
        decreases 2 - j;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
