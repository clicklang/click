# A new block a loop may have left alone is not compared with a stale pointer

The body only sets `z` to null, and it may not run. After the loop `z` may still be
to the new block it held before.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int *r, int c) {
    int *m = make();
    int *z = m;
    int i = 0;
    while (i < c) {
        z = 0;
        i = i + 1;
    }
    int same = z == r;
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

int32 f(int32* r, int32 c) {
    requires 0 <= c;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= c;
        decreases c - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
