# A new block a loop copied in halves is not compared with a stale pointer

The loop copies the new block's pointer from `x` to `y` as two integers. Nothing
shows that `r` points to a live object, so the two are not compared.

```c filename=t.c
#include <stdlib.h>
union word {
    int *p;
    int half[2];
};
int *make(void);
int f(union word *x, union word *y, int *r) {
    int *m = make();
    x->p = m;
    y->p = r;
    for (int j = 0; j < 2; j++) {
        y->half[j] = x->half[j];
    }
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

int32 f(union word* x, union word* y, int32* r) {
    owns *x;
    owns *y;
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
