# A pointer a call returned is usable once its realloc failed

A failed `realloc` leaves the block of `p` alive, so `k`, which is `p`, may be
compared again. A pointer to another block may be compared before the test.

```c filename=t.c
#include <stdlib.h>
int *same(int *q);
int f(int *other) {
    int *p = malloc(8);
    if (!p) return 0;
    int *k = same(p);
    int *o = same(other);
    int *t = realloc(p, 16);
    int r = o == 0;
    if (!t) {
        r = k == 0;
        free(p);
        return r;
    }
    free(t);
    return r;
}
```

```click
verifying "t.c";

extern int32* same(int32* q) { ensures result == q; }

int32 f(int32* other) { owns other[0..1]; ensures 0 <= result; }
```

```expect
pass
```
