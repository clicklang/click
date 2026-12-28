# A new block a call in a loop moved is not compared with a stale pointer

`b->p` holds the new block when the loop calls `move(b)`, which may copy it to
`b->q`. No argument of the call is the new block itself.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
    int n;
};
int *make(void);
void move(struct box *b);
int f(struct box *b, int *r) {
    int *m = make();
    b->p = m;
    b->q = r;
    int i = 0;
    while (i < 1) {
        move(b);
        i = i + 1;
    }
    int found = b->q == r;
    free(m);
    return found;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern void move(struct box* b) {
    owns *b;
}

int32 f(struct box* b, int32* r) {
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
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
