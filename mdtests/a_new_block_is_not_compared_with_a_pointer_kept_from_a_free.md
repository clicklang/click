# A new block is not compared with a pointer that may be to the freed one

A caller may pass one pointer twice. `malloc` may then return the freed address, and
`q == n` uses a pointer whose value is indeterminate, which GCC takes to differ from
`n`. The result is stored, not branched on, and is refused all the same.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    free(p);
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
