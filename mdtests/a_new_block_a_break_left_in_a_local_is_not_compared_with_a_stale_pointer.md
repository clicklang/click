# A new block a `break` left in a local is not compared with a stale pointer

Only the `break` leaves the new block in `t`. The other way out leaves `r` there,
so after the loop `t` is known only as some pointer, which may be to that block.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int *r, int c) {
    int *m = make();
    int *t = r;
    int i = 0;
    while (i < 1) {
        if (c) {
            t = m;
            break;
        }
        i = i + 1;
    }
    int same = t == r;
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
