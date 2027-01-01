# A pointer is compared after loops over integers beside a new block

An integer read from memory may be half of the new block's pointer. The first
loop reads none but to put it back where it was, and the second says what it
writes, which is not `y`.

```c filename=t.c
#include <stdlib.h>
union word {
    int *p;
    int half[2];
};
int *make(void);
int f(union word *x, union word *y, int *r, int *a, int *b, int c) {
    int *m = make();
    x->p = m;
    y->p = r;
    int j;
    for (j = 0; j < 2; j++) {
        a[j] = a[j] ^ c;
        b[j] = c;
    }
    for (j = 0; j < 2; j++) {
        a[j] = b[j];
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

int32 f(union word* x, union word* y, int32* r, int32* a, int32* b, int32 c) {
    owns *x;
    owns *y;
    views r[0..1];
    owns a[0..2];
    owns b[0..2];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= j and j <= 2;
        invariant y->p == r;
        decreases 2 - j;
    }
    step_until(loop(1).entry);
    loop {
        invariant 0 <= j and j <= 2;
        invariant y->p == r;
        owns a[0..2];
        owns b[0..2];
        decreases 2 - j;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
