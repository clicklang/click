# A new block a loop copied by bytes is not compared with a stale pointer

The loop copies the new block's pointer from `b->q` to `b->p` one byte at a time.
Nothing shows that `r` points to a live object.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b, int *r) {
    int *m = make();
    b->q = m;
    b->p = r;
    unsigned char *s = (unsigned char *)(void *)b;
    for (int i = 0; i < 8; i++) {
        s[i] = s[8 + i];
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

int32 f(struct box* b, int32* r) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns *b;
        invariant 0 <= i and i <= 8;
        decreases 8 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
