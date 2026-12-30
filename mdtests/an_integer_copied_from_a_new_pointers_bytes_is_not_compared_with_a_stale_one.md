# An integer copied from a new pointer's bytes is not compared with a stale one

`b` holds the bytes of `n`, so it is an integer made from the new block's
pointer, however it got there. Copying it again changes nothing.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q) {
    int *n = make();
    uintptr_t b;
    memcpy(&b, &n, sizeof(b));
    uintptr_t d;
    memcpy(&d, &b, sizeof(d));
    int same = d == (uintptr_t)q;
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

int32 f(int32* q) {
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
