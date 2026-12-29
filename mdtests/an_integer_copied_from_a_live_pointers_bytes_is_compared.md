# An integer copied from a live pointer's bytes is compared

`a` holds the bytes of the new block's pointer, but the contract shows `q` live.
`b` is copied from the slot beside it, which holds `r`, so neither side of its
comparison is new.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q, int *r, int *o) {
    int *n = make();
    int *p[2];
    p[0] = n;
    p[1] = r;
    uintptr_t a;
    uintptr_t b;
    memcpy(&a, &p[0], sizeof(a));
    memcpy(&b, &p[1], sizeof(b));
    int same = a == (uintptr_t)q;
    int other = b == (uintptr_t)o;
    free(n);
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

int32 f(int32* q, int32* r, int32* o) {
    views q[0..1];
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
