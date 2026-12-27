# A loop may read a field after a call and set it last

Each pass makes a call before it reads `b->p` and frees a block later. The pass
ends with `b->p` null, so the next one reads no freed pointer. It does not matter
that the block was in `b->p` for a while, or that the call may have changed
memory.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
void log_pass(int *count);
int f(struct box *b, int *count, int n) {
    int empty = 0;
    int i = 0;
    while (i < n) {
        log_pass(count);
        empty = b->p == 0;
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
        }
        b->p = 0;
        i = i + 1;
    }
    return empty;
}
```

```click
verifying "t.c";

extern void log_pass(int32* count) {
    owns count[0..1];
}

int32 f(struct box* b, int32* count, int32 n) {
    owns *b;
    owns count[0..1];
    requires 0 <= n;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        invariant empty == 0 or empty == 1;
        decreases n - i;
    }
}
```

```expect
pass
```
