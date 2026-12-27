# A field that a loop clears on one path only is not usable after it

The loop frees `m`, which `b->p` held before the loop, and clears `b->p` only
when `k` is zero. The two ways out of the loop leave different values in it, and
one of them points into the freed block.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b, int k) {
    int *m = make();
    b->p = m;
    int i = 0;
    while (i < 1) {
        free(m);
        if (k == 0) {
            b->p = 0;
        }
        i = i + 1;
    }
    return b->p == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b, int32 k) {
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
fail: use of a pointer into a freed allocation
```
